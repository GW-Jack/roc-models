# <Name> model

<One paragraph. What judgment the model decides, which compiler stage it checks, and how it talks to the compiler:
oracle on real compilations, generator of Roc programs, or both.>

## Requirements

- <toolchain and version, with an install command>
- A Debug `roc` binary (`zig build roc` in a `roc` checkout) or one built with `-Ddev-diagnostics`. <Name the `transport/` helper and upstream hook it reads, if any.>

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 200
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). Output goes to `out/`.

## How it works

<Short. The pipeline from Roc source to verdict, and what a disagreement means.>

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point |
| ... | ... |

## Rules and format

- `RULES.md`: the rules the model checks, each mapped to design.md and to the compiler code that enforces it.
- `FORMAT.md`: the dump format the model reads, and what the export drops.

## Limits

<What is not modeled, and what the export drops. Everything here is something the model cannot catch.>

## Bugs found

<Links to the issues this model found.>
