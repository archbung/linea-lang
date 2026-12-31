"""Elaborate a layout-based effects file to ordinary Linea, then check it."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TYPES = {"Bit", "Unit", "Nat"}
CONSTANTS = {"On": "Bit", "Off": "Bit", "Star": "Unit", "Zero": "Nat"}
FUNCTIONS = {"flip": ("Bit", "Bit", "flipBit"), "ignore": ("Bit", "Unit", "ignoreBit"),
             "succ": ("Nat", "Nat", "Succ")}
LOWER = r"[a-z][A-Za-z0-9_]*"
UPPER = r"[A-Z][A-Za-z0-9_]*"
NAME = rf"(?:{UPPER}\.)?{LOWER}"


@dataclass(frozen=True)
class Line:
    number: int
    text: str

    def fail(self, message):
        raise ValueError(f"line {self.number}: {message}")

    def match(self, pattern, message):
        result = re.fullmatch(pattern, self.text)
        if not result:
            self.fail(message)
        return result.groups()


def blocks(source):
    """Top-level blocks with one layout column for statements or clauses."""
    current = None
    for number, raw in enumerate(source.splitlines(), 1):
        text = raw.partition("--")[0].rstrip()
        if not text:
            continue
        line = Line(number, text.lstrip())
        if "\t" in text or len(text) - len(line.text) not in (0, 2):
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


@dataclass
class Clause:
    op: Op
    answer: str | None  # None explicitly delegates to the next handler.


@dataclass
class Definition:
    name: str
    ty: Type
    calls: list
    clauses: dict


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
        term = op.tag
        if arg:
            payload, ty = value(line, arg, env)
            if op.argument != ty:
                line.fail(f"{name} expects {op.argument}, found {ty}")
            term = f"({term} {payload})"
        return Call(line, binder, op, term, Type(frozenset([op.effect]), op.reply))

    def clause(self, line):
        name, arg, k, body = line.match(
            rf"({NAME}) +(?:({LOWER}) +)?({LOWER}) *-> *(.+)", "expected op [argument] k -> ...")
        op = self.resolve(line, name)
        if bool(op.argument) != bool(arg) or arg == k:
            line.fail(f"invalid binders for {name}")
        if body == "forward":
            return Clause(op, None)
        fn, _, expression = body.partition(" ")
        if fn != k:
            line.fail(f"expected {k} applied to a reply, or forward")
        reply, ty = value(line, expression.strip(), {arg: ("payload", op.argument)} if arg else {})
        if ty != op.reply:
            line.fail(f"{name} expects reply {op.reply}, found {ty}")
        return Clause(op, reply)

    def definition(self, head, body):
        name, rhs = head.match(rf"({LOWER}) *= *(.+)", "expected name = ...")
        if name in self.defs or name == "pure" or any(name in ops for ops in self.effects.values()):
            head.fail(f"repeated or reserved definition {name}")
        clauses = {}
        if rhs.startswith("handle "):
            subject, = head.match(rf"{LOWER} *= *handle +({LOWER}) +with", "expected handle name with")
            if subject not in self.defs or not body:
                head.fail("expected an earlier computation and at least one clause")
            lines = [Line(head.number, subject)]
            for line in body:
                clause = self.clause(line)
                if clause.op in clauses:
                    line.fail("repeated handler clause")
                clauses[clause.op] = clause
        elif rhs == "do" and body:
            lines = body
        elif not body and rhs != "do":
            lines = [Line(head.number, rhs)]
        else:
            head.fail("expected do statements or handler clauses")

        env, calls, row = {}, [], set()
        for index, line in enumerate(lines):
            call = self.call(line, env)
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
        self.defs[name] = Definition(name, Type(frozenset(row), calls[-1].ty.result), calls, clauses)

    def handler(self, d, label):
        ops = list(self.effects[label].values())
        if ops[0] not in d.clauses:
            return "h" + label
        branches = []
        for op in ops:
            reply = d.clauses[op].answer
            payload = "payload " if op.argument else ""
            request = f"({op.tag} payload)" if op.argument else op.tag
            body = f"h{label} {request} resume" if reply is None else f"resume {reply}"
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

    def linea(self):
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
        library = (ROOT / "Effects.linea").read_text()
        helpers = r"""deliver : (%0 A : Type) -> (%0 X : Type) -> %1 A -> %1 (%1 A -> X) -> X
deliver A X a k = k a

flipBit : %1 Bit -> Bit
flipBit b = Bit.elim (\_ -> Bit) On Off b

ignoreBit : %1 Bit -> Unit
ignoreBit b = Bit.elim (\_ -> Unit) Star Star b"""
        # All generated data must follow Unit and precede the first equation.
        declarations, marker, functions = library.partition("Clause :")
        if not marker:
            raise ValueError("expected Clause declaration in Effects.linea")
        runs = [f"#run prog{name} {self.defs[name].ty.result} (\\x -> x)" for name in self.runs]
        return "\n\n".join([declarations] + data + [marker + functions, helpers] + families +
                            [self.emit(d) for d in self.defs.values()] + runs) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true", help="show the checked Linea source")
    mode.add_argument("--rows", action="store_true", help="show the inferred types")
    args = parser.parse_args()
    try:
        program = Program(args.path.read_text())
        source = program.linea()
        with TemporaryDirectory() as temp:
            path = Path(temp) / "generated.linea"
            path.write_text(source)
            result = subprocess.run([ROOT / ".lake/build/bin/surface", "--universes", "--prelude", path],
                                    stdout=subprocess.PIPE, text=True)
        if result.returncode:
            return result.returncode
        if args.emit:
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
