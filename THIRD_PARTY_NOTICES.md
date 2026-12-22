# Third-party notices

Parts of lojok are Mojo adaptations of Lean 4 [v4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0)
and [v4.38.0-rc1](https://github.com/leanprover/lean4/tree/v4.38.0-rc1).
The following upstream material is available under the
[Apache License 2.0](LICENSES/Apache-2.0.txt).

| lojok material | Lean 4 sources | Upstream copyright |
|---|---|---|
| Term operations in `lojok/expr.mojo` | `instantiate.cpp`, `abstract.cpp`, `expr_eq_fn.cpp` | Microsoft Corporation, 2013–2014 |
| Universe levels in `lojok/level.mojo` | `level.cpp` | Microsoft Corporation, 2013 |
| The complete level comparison in `lojok/level.mojo` | `Lean/Level.lean` | Microsoft Corporation, 2018 |
| Reference checking in `lojok/kernel.mojo` | `type_checker.cpp` | Microsoft Corporation, 2013–2014 |
| Inductive and quotient checking in `lojok/inductive.mojo` and `lojok/quot.mojo` | `inductive.cpp`, `quot.cpp` | Microsoft Corporation, 2018 |
| Replay and export checking in `lojok/replay.mojo`, `lojok/check.mojo` and `lojok/quot.mojo` | `Lean/Replay.lean`, `LeanChecker.lean` | Kim Morrison, 2023 |
| The format 3.2 reader in `lojok/loader.mojo` | `LeanExport/Parse.lean`, `LeanExport/Scan/Scanner.lean` | Lean FRO, LLC, 2025–2026 |
| JSON parsing in `lojok/json.mojo` | `Lean/Data/Json/Parser.lean` | Gabriel Ebner, 2019 |

Some fixtures in `tests/` derive from examples in the
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena),
which also distributes its material under the
[Apache License 2.0](LICENSES/Apache-2.0.txt).
