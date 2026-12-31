# Getting started

Use Git with SHA-256 repository support and [install elan](https://github.com/leanprover/elan#installation),
the Lean toolchain manager. Make sure `lake` is on your path.
Run the following commands in a terminal.

```sh
git clone https://github.com/archbung/linea-lang.git
cd linea-lang
lake build
```

Elan reads [lean-toolchain](../lean-toolchain) in this directory and
downloads the pinned Lean toolchain on first use. The first build also
compiles the checker and the command-line tools. Run the rest of the
commands from this directory.

## Check a first file

Save this as `first.linea`. Start both lines in the first column.

```linea
next : %1 Nat -> Nat
next x = Succ x
```

```sh
lake exe surface --prelude first.linea
```

You should see `checked next`. The first line declares the type of
`next`. The second gives its definition. The [prelude](standard-library.md#how-the-prelude-is-built)
supplies the natural numbers, with `Zero` for zero and `Succ` for the
successor. The `%1` means the function must use its input once.

## Make the checker explain a mistake

Change the second line to `next x = Zero` and run the same command.
The result has the right type, but it ignores `x`.

```text
first.linea:2:6: error[usage] linear binder 'x' is unused
  | next x = Zero
  |      ^
first.linea:1:8: note signature declared here
```

Restore `next x = Succ x` and check again. If you intended a constant
function instead, change the signature to `next : Nat -> Nat`. A plain
arrow allows the function to ignore its argument.
See [common diagnostics and repairs](diagnostics.md) for more examples.

## Evaluate a number

After restoring the original definition, add this line to the end
of `first.linea` and rerun `lake exe surface --prelude first.linea`.

```linea
#run next Zero
```

You should see `checked next` and then `Succ Zero`. You can add more
[`#run` commands](surface.md#run-a-closed-expression) at the end of the file.

You can also evaluate a closed term in [explicit Core](explicit-core.md),
where every application records its grade. Try this addition of one and two.

```sh
lake exe core check examples/add.core
lake exe core eval examples/add.core
```

The commands print `accepted` and `3`. Open [add.core](../examples/add.core)
to see the full input. For the shorter surface program and its equations,
continue to [language basics](language-basics.md).
