"""Elaborate a layout-based effects file to ordinary Linea, then check it."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import indent

ROOT = Path(__file__).resolve().parents[1]
TYPES = {"Bit", "Unit", "Nat"}
CONSTANTS = {"On": "Bit", "Off": "Bit", "Star": "Unit", "Zero": "Nat"}
FUNCTIONS = {"open": ("Bit", "Ticket", "Open"),
             "flip": ("Bit", "Bit", "flipBit"), "ignore": ("Bit", "Unit", "ignoreBit"),
             "succ": ("Nat", "Nat", "Succ")}
LOWER = r"[a-z][A-Za-z0-9_]*"
UPPER = r"[A-Z][A-Za-z0-9_]*"
NAME = rf"(?:{UPPER}\.)?{LOWER}"


@dataclass(frozen=True)
class Line:
    number: int
    text: str
    indent: int = 0

    def fail(self, message):
        raise ValueError(f"line {self.number}: {message}")

    def match(self, pattern, message):
        result = re.fullmatch(pattern, self.text)
        if not result:
            self.fail(message)
        return result.groups()


def blocks(source):
    """Group declarations and retain layout for nested tail scopes."""
    current = None
    for number, raw in enumerate(source.splitlines(), 1):
        text = raw.partition("--")[0].rstrip()
        if not text:
            continue
        line = Line(number, text.lstrip(), len(text) - len(text.lstrip()))
        if "\t" in text or line.indent % 2:
            line.fail("indent statements and clauses by two spaces")
        if text == line.text:
            if current:
                yield current
            current = line, []
        elif current:
            current[1].append(line)
        else:
            line.fail("expected a declaration")
    if current:
        yield current


@dataclass(frozen=True)
class Op:
    effect: str
    name: str
    argument: str | None
    reply: str
    tag: str


@dataclass(frozen=True)
class Type:
    row: frozenset
    result: str

    def __str__(self):
        return f"Eff [{', '.join(sorted(self.row))}] {self.result}"


@dataclass
class Call:
    line: Line
    binder: str | None
    op: Op | None
    term: str
    ty: Type
    reference: bool = False
    payload: str = ""


@dataclass(frozen=True)
class Action:
    kind: str
    value: str = ""
    children: tuple = ()

    def has(self, kind):
        return self.kind == kind or any(child.has(kind) for child in self.children)


def action(line, body, op, arg, k):
    """Infer how a clause uses its continuation, independently of its payload."""
    env = {arg: ("payload", op.argument)} if arg else {}

    def typed(text, expected):
        term, ty = value(line, text.strip(), env)
        if ty != expected:
            line.fail(f"{op.name} expects reply {expected}, found {ty}")
        return term

    def parse(text):
        text = text.strip()
        if text == "abort":
            return Action("abort")
        if text.startswith("both "):
            pair = text[5:].strip()
            depth = 0
            for i, char in enumerate(pair):
                depth += (char == "(") - (char == ")")
                if depth == 0:
                    right = pair[i + 1:].strip()
                    if i and right.startswith("(") and right.endswith(")"):
                        return Action("both", children=(parse(pair[1:i]), parse(right[1:-1])))
                    break
            line.fail("expected both (k value) (k value)")
        if text.startswith("if "):
            if " if " in text:
                line.fail("nested conditionals need separate clauses")
            test, yes, no = Line(line.number, text).match(
                r"if +(.+?) +then +(.+?) +else +(.+)", "expected if bit then action else action")
            return Action("if", typed(test, "Bit"), (parse(yes), parse(no)))
        if text.startswith("attempt "):
            bit, child = Line(line.number, text).match(
                r"attempt +(\w+) +\((.+)\)", "expected attempt bit (action)")
            return Action("attempt", typed(bit, "Bit"), (parse(child),))
        fn, _, expr = text.partition(" ")
        if fn != k:
            line.fail(f"expected {k} applied to a reply, forward or a control action")
        return Action("reply", typed(expr, op.reply))

    return parse(body)


@dataclass
class Clause:
    op: Op
    answer: Action | None  # None explicitly delegates to the next handler.


@dataclass
class Definition:
    name: str
    ty: Type
    calls: list
    clauses: dict
    scopes: dict
    control: bool


def value(line, text, env):
    """Infer the small value fragment and rename binders before code generation."""
    while text.startswith("(") and text.endswith(")"):
        text = text[1:-1].strip()
    if text in env:
        return env[text]
    if text in CONSTANTS:
        return text, CONSTANTS[text]
    fn, _, rest = text.partition(" ")
    if fn in FUNCTIONS:
        domain, result, name = FUNCTIONS[fn]
        arg, ty = value(line, rest.strip(), env)
        if ty != domain:
            line.fail(f"{fn} expects {domain}, found {ty}")
        return f"({name} {arg})", result
    line.fail(f"unknown value {text!r}")


class Program:
    def __init__(self, source):
        self.effects = {}
        self.defs = {}
        self.runs = []
        for head, body in blocks(source):
            if head.text.startswith("effect "):
                self.effect(head, body)
            elif head.text.startswith("#run "):
                name, = head.match(rf"#run +({LOWER})", "expected #run followed by a name")
                if body or name not in self.defs:
                    head.fail("expected an earlier computation")
                ty = self.defs[name].ty
                if ty.row:
                    head.fail(f"unhandled effects in {name}: {ty}")
                self.runs.append(name)
            else:
                self.definition(head, body)

    def effect(self, head, body):
        effect, = head.match(rf"effect +({UPPER}) +where", "expected effect Name where")
        if effect in self.effects or not body:
            head.fail("empty or repeated effect")
        ops = self.effects[effect] = {}
        for line in body:
            if line.indent != 2:
                line.fail("expected an operation at two spaces")
            name, arg, result = line.match(
                rf"({LOWER}) *: *(?:({UPPER}) *-> *)?({UPPER})", "expected an operation signature")
            if name in ops or name in self.defs or name in ("pure", "forward"):
                line.fail(f"repeated or reserved operation {name}")
            if result not in TYPES or (arg and arg not in TYPES):
                line.fail("expected Bit, Unit or Nat")
            ops[name] = Op(effect, name, arg, result, f"Request{len(self.effects)}x{len(ops)}")

    def resolve(self, line, ref):
        owner, _, name = ref.rpartition(".")
        choices = [ops[name] for label, ops in self.effects.items()
                   if (not owner or owner == label) and name in ops]
        if len(choices) != 1:
            line.fail(f"ambiguous or unknown operation {ref}")
        return choices[0]

    def call(self, line, env):
        binder, name, arg = line.match(
            rf"(?:({LOWER}) *<- *)?({NAME})(?: +(.+))?", "expected a call or binding")
        if name == "pure":
            term, result = value(line, arg or "", env)
            return Call(line, binder, None, term, Type(frozenset(), result))
        if name in self.defs:
            if arg:
                line.fail("named computations take no arguments")
            return Call(line, binder, None, name, self.defs[name].ty, reference=True)
        op = self.resolve(line, name)
        if bool(op.argument) != bool(arg):
            line.fail(f"wrong arity for {name}")
        payload = ""
        term = op.tag
        if arg:
            payload, ty = value(line, arg, env)
            if op.argument != ty:
                line.fail(f"{name} expects {op.argument}, found {ty}")
            term = f"({term} {payload})"
        return Call(line, binder, op, term, Type(frozenset([op.effect]), op.reply), payload=payload)

    def clause(self, line):
        name, arg, k, body = line.match(
            rf"({NAME}) +(?:({LOWER}) +)?({LOWER}) *-> *(.+)", "expected op [argument] k -> ...")
        op = self.resolve(line, name)
        if bool(op.argument) != bool(arg) or arg == k:
            line.fail(f"invalid binders for {name}")
        if body == "forward":
            return Clause(op, None)
        if k in ("both", "abort", "if", "attempt", "forward"):
            line.fail("reserved continuation name")
        return Clause(op, action(line, body, op, arg, k))

    def definition(self, head, body):
        name, rhs = head.match(rf"({LOWER}) *= *(.+)", "expected name = ...")
        if name in self.defs or name == "pure" or any(name in ops for ops in self.effects.values()):
            head.fail(f"repeated or reserved definition {name}")
        clauses, scopes = {}, {}
        if rhs.startswith("handle "):
            subject, = head.match(rf"{LOWER} *= *handle +({LOWER}) +with", "expected handle name with")
            if subject not in self.defs or not body:
                head.fail("expected an earlier computation and at least one clause")
            lines = [Line(head.number, subject)]
            for line in body:
                if line.indent != 2:
                    line.fail("expected a clause at two spaces")
                clause = self.clause(line)
                if clause.op in clauses:
                    line.fail("repeated handler clause")
                clauses[clause.op] = clause
        elif rhs == "do" and body:
            lines, indent = [], 2
            for line in body:
                if line.indent != indent:
                    line.fail("expected a statement at the current scope depth")
                if line.text.startswith("finally "):
                    var, = line.match(rf"finally +\(close +({LOWER})\) +do",
                                      "expected finally (close owner) do")
                    scopes.setdefault(len(lines), []).append((var, line))
                    indent += 2
                else:
                    lines.append(line)
            if len(lines) in scopes:
                head.fail("empty cleanup scope")
        elif not body and rhs != "do":
            lines = [Line(head.number, rhs)]
        else:
            head.fail("expected do statements or handler clauses")

        env, calls, row = {}, [], set()
        control = bool(scopes) or any(c.answer and c.answer.kind != "reply" for c in clauses.values())
        for index, line in enumerate(lines):
            for i, (var, origin) in enumerate(scopes.get(index, [])):
                if var not in env or env[var][1] != "Ticket":
                    origin.fail("close requires a bound Ticket")
                scopes[index][i] = env[var][0]
            call = self.call(line, env)
            if call.reference and self.defs[call.term].control:
                control = True
            calls.append(call)
            row.update(call.ty.row)
            if call.binder:
                if call.binder in env or index == len(lines) - 1:
                    line.fail("repeated binder or missing final computation")
                env[call.binder] = (f"v{index}", call.ty.result)
            elif index < len(lines) - 1 and call.ty.result != "Unit":
                line.fail(f"bind the {call.ty.result} result explicitly")

        # Removing a label requires a total handler. An explicit forward
        # preserves the outer occurrence even if other operations are handled.
        for effect in sorted({op.effect for op in clauses}):
            if effect not in row:
                head.fail(f"{effect} is absent from {subject}")
            ops = list(self.effects[effect].values())
            for op in ops:
                if op not in clauses:
                    head.fail(f"missing clause {effect}.{op.name}")
            if all(clauses[op].answer is not None for op in ops):
                row.remove(effect)
        self.defs[name] = Definition(name, Type(frozenset(row), calls[-1].ty.result), calls, clauses, scopes, control)

    def handler(self, d, label):
        ops = list(self.effects[label].values())
        if ops[0] not in d.clauses:
            return "h" + label
        branches = []
        for op in ops:
            reply = d.clauses[op].answer
            payload = "payload " if op.argument else ""
            request = f"({op.tag} payload)" if op.argument else op.tag
            body = f"h{label} {request} resume" if reply is None else f"resume {reply.value}"
            branches.append(f"(\\{payload}resume -> {body})")
        return (f"(\\op -> Sig{label}.elim (\\o -> %1 (%1 Reply{label} o -> X) -> X) "
                + " ".join(branches) + " op)")

    def emit(self, d):
        labels = sorted(d.ty.row)
        args = "".join(f" h{label}" for label in labels)
        types = "".join(f"Clause Sig{label} Reply{label} X -> " for label in labels)
        signature = f"prog{d.name} : (%0 X : Type) -> {types}%1 (%1 {d.ty.result} -> X) -> X"
        if len(labels) == 1:
            label, = labels
            signature = f"prog{d.name} : Eff Sig{label} Reply{label} {d.ty.result}"
        # Later calls stay under the continuation of every preceding request.
        rest = ""
        for index in reversed(range(len(d.calls))):
            c = d.calls[index]
            if not rest:
                k = "done"
            elif c.binder:
                k = f"(\\v{index} -> {rest})"
            else:
                k = f"(\\u -> Unit.elim (\\_ -> X) ({rest}) u)"
            if c.op:
                rest = f"h{c.op.effect} {c.term} {k}"
            elif c.reference:
                hs = "".join(" " + self.handler(d, label) for label in sorted(c.ty.row))
                rest = f"prog{c.term} X{hs} {k}"
            else:
                rest = f"deliver {c.ty.result} X {c.term} {k}"
        return f"{signature}\nprog{d.name} X{args} done = {rest}"

    def linea(self, modules=False, check_only=False):
        data, families = [], []
        for label, ops in self.effects.items():
            fields, replies = [], []
            for op in ops.values():
                arg = f"%1 {op.argument} -> " if op.argument else ""
                fields.append(f"  {op.tag} : {arg}Sig{label}")
                replies.append(f"(\\_ -> {op.reply})" if op.argument else op.reply)
            data.append(f"data Sig{label} : Type where\n" + "\n".join(fields))
            families.append(f"Reply{label} : Sig{label} -> Type\nReply{label} op = "
                            f"Sig{label}.elimW {{1}} (\\_ -> Type) {' '.join(replies)} op")
        helpers = r"""deliver : (%0 A : Type) -> (%0 X : Type) -> %1 A -> %1 (%1 A -> X) -> X
deliver A X a k = k a

flipBit : %1 Bit -> Bit
flipBit b = Bit.elim (\_ -> Bit) On Off b

ignoreBit : %1 Bit -> Unit
ignoreBit b = Bit.elim (\_ -> Unit) Star Star b"""
        definitions = [self.emit(d) for d in self.defs.values() if not d.control]
        control = Control(self.defs)
        for d in self.defs.values():
            if d.control and not d.ty.row:
                definitions.extend(control.compile(d))
        for d in self.defs.values():
            if d.control and d.name not in control.checked:
                raise ValueError(f"{d.name} needs a closed handler to check its control obligations")
        runs = []
        for name in self.runs:
            d = self.defs[name]
            suffix = "" if d.control else f" {d.ty.result} (\\x -> x)"
            runs.append(f"#run prog{name}{suffix}")
        if modules:
            operations = {"Sig" + name for name in self.effects} | {"Reply" + name for name in self.effects}
            operations.update(op.tag for ops in self.effects.values() for op in ops.values())
            client = [helpers, *definitions] + ([] if check_only else runs)
            return module("Operations", data + families, set()), module("Main", client, operations)
        library = (ROOT / "Effects.linea").read_text()
        resources = (ROOT / "Control.linea").read_text()
        resource_data, split, resource_code = resources.partition("release :")
        if not split:
            raise ValueError("expected release declaration in Control.linea")
        return "\n\n".join([resource_data] + data +
                            [library, helpers, split + resource_code] +
                            families + definitions + runs) + "\n"


@dataclass
class Step:
    call: Call
    binder: str
    argument: str
    handler: tuple | None
    pending: tuple
    closes: list


class Control:
    """Specialize finite closed prompts. Linea evaluates every reply and branch."""

    def __init__(self, defs):
        self.defs = defs
        self.checked = set()
        self.serial = 0
        self.budget = 4096

    def fresh(self):
        self.serial += 1
        return f"local{self.serial}"

    def clause(self, clause):
        op, action = clause.op, clause.answer
        cancel = action.has("abort")
        many = action.has("both")
        self.console |= op.effect in ("Console", "IO") or action.has("attempt")
        self.many |= many

        def emit(a):
            if a.kind == "abort":
                return f"resume (Stop {{A = {op.reply}}})"
            if a.kind == "reply":
                arg = f"(Reply {{A = {op.reply}}} {a.value})" if cancel else a.value
                return f"resume {arg}"
            if a.kind == "attempt":
                return f"Attempted {self.param} {a.value} ({emit(a.children[0])})"
            left, right = map(emit, a.children)
            if a.kind == "if":
                return f"Bit.elim (\\_ -> {self.report}) ({right}) ({left}) {a.value}"
            return f"Branch {self.param} ({left}) ({right})"

        name = self.fresh()
        payload = f"%1 {op.argument} -> " if op.argument else ""
        binder = "payload " if op.argument else ""
        grade = "%w" if many else "%1"
        reply = f"Decision {op.reply}" if cancel else op.reply
        self.helpers.append(
            f"{name} : {payload}{grade} (%1 {reply} -> {self.report}) -> {self.report}\n"
            f"{name} {binder}resume = {emit(action)}")
        return name, cancel

    def expand(self, d, handlers, pending, target):
        """Inline named calls with fresh locals. Only forward consults an outer clause."""
        self.checked.add(d.name)
        handlers = handlers.copy()
        for op, clause in d.clauses.items():
            if clause.answer:
                handlers[op] = self.clause(clause)
        names = {}
        owned = []
        for index, call in enumerate(d.calls):
            self.budget -= 1
            if self.budget < 0:
                call.line.fail("control expansion exceeds 4096 calls")
            owned.extend(names[x] for x in d.scopes.get(index, []))
            active = pending + tuple(owned)
            binder = target if index == len(d.calls) - 1 else self.fresh()
            if call.reference:
                self.expand(self.defs[call.term], handlers, active, binder)
            else:
                term = call.payload if call.op else call.term
                arg = re.sub(r"\bv[0-9]+\b", lambda m: names[m[0]], term)
                handler = handlers[call.op] if call.op else None
                self.steps.append(Step(call, binder, arg, handler, active, []))
            names[f"v{index}"] = binder
            if index < len(d.calls) - 1 and not call.binder:
                self.steps[-1].closes.append(("Unit", binder))
        self.steps[-1].closes.extend(("Ticket", x) for x in reversed(owned))

    def compile(self, d):
        self.helpers, self.steps = [], []
        self.console = self.many = False
        result = d.ty.result
        self.param = f"{{A = {result}}}"
        self.report = f"Report {result}"
        self.expand(d, {}, (), "result")
        if self.many and self.console:
            raise ValueError(f"{d.name}: cannot replay console actions")
        rest = f"Returned {self.param} result"
        for step in reversed(self.steps):
            for ty, var in reversed(step.closes):
                if ty == "Unit":
                    rest = f"Unit.elim (\\_ -> {self.report}) ({rest}) {var}"
                else:
                    rest = f"release {result} {var} ({rest})"
            cont = f"(\\{step.binder} -> {rest})"
            reply = step.call.ty.result
            if not step.handler:
                rest = f"deliver {reply} ({self.report}) {step.argument} {cont}"
                continue
            invoke, cancel = step.handler
            if cancel:
                stop = f"Cancelled {self.param}"
                for owner in step.pending:
                    stop = f"release {result} {owner} ({stop})"
                cont = (f"(\\decision -> Decision.elim {reply} (\\_ -> {self.report}) "
                        f"({stop}) {cont} decision)")
            arg = f" {step.argument}" if step.argument else ""
            rest = f"{invoke}{arg} {cont}"
        return self.helpers + [f"prog{d.name} : {self.report}\nprog{d.name} = {rest}"]


def module(name, parts, operations):
    """Qualify generated globals. User binders already have fresh local names."""
    owners = [
        ("Prelude.Foundation", "F", {"Unit", "Bit", "Star", "Off", "On"}),
        ("Prelude.Nat", "N", {"Nat", "Zero", "Succ"}),
        ("Std.Control", "C", {"Ticket", "Open", "Report", "Returned", "Cancelled",
                              "Closed", "Attempted", "Branch", "Decision", "Stop", "Reply", "release"}),
        ("Std.Effects", "E", {"Eff", "Clause"}),
        ("Operations", "O", operations),
    ]
    imports = []
    source = "\n\n".join(parts)
    for unit, alias, keys in owners:
        if not keys:
            continue
        pattern = r"(?<![\w.])(" + "|".join(sorted(keys)) + r")\b"
        source, count = re.subn(pattern, lambda m: alias + "." + m[0], source)
        if count:
            imports.append(f"import {unit} as {alias}")
    return f"module {name} where\n" + indent("\n".join(imports) + "\n\n" + source, "  ") + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--modules", action="store_true", help="check separate operations and client modules")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="check definitions without printing observations")
    mode.add_argument("--emit", action="store_true", help="show the checked Linea source")
    mode.add_argument("--rows", action="store_true", help="show the inferred types")
    args = parser.parse_args()
    if args.check and not args.modules:
        parser.error("--check requires --modules")
    try:
        program = Program(args.path.read_text())
        with TemporaryDirectory() as temp:
            path = Path(temp) / "Main.linea"
            if args.modules:
                ops, source = program.linea(True, args.check)
                (path.parent / "Operations.linea").write_text(ops)
                command = ["--entry", path, ROOT]
            else:
                source = program.linea()
                command = ["--prelude", path]
            path.write_text(source)
            result = subprocess.run([ROOT / ".lake/build/bin/surface", *command],
                                    stdout=subprocess.PIPE, text=True)
        if result.returncode:
            return result.returncode
        if args.check:
            return 0
        if args.emit:
            if args.modules:
                print(ops, end="")
            print(source, end="")
        elif args.rows:
            for d in program.defs.values():
                print(f"{d.name} : {d.ty}")
        else:
            for line in result.stdout.splitlines():
                if not line.startswith("checked "):
                    print(line)
        return 0
    except (OSError, ValueError, RecursionError) as error:
        print(f"{args.path}: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
