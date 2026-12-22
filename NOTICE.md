# Sources and changes

All sources are under the Apache License 2.0. Files keep their original copyright headers.

| Directory | Source | Changes |
| --- | --- | --- |
| `TauTrack/` | [rmorleysmith/morley-smith-workshop](https://github.com/rmorleysmith/morley-smith-workshop) at `f6407b6d`, `tau-track/`. Copyright Richard Morley-Smith. [doi:10.5281/zenodo.24966434](https://doi.org/10.5281/zenodo.24966434) | Reduced to what the four theorems need, ported to Lean 4.34.1 |
| `TauCeti/` | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) at `0ebf08ec`, and some proofs from `3bed7e37`. Copyright the Tau Ceti contributors | Same. `RepresentationTheory/Rep/IntFunLike.lean` is new |
| `Backport/` | [Mathlib](https://github.com/leanprover-community/mathlib4) at `31ce06ea`. Copyright the authors named in each file | Declarations missing from Mathlib `d13f23b7`, adapted to it. Those that would clash with it are renamed with a prime |
| `TunnellPort/` | Definitions and statements from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) at `e688457d`. Copyright 2025 The Formal Conjectures Authors | New proofs |
| `openai-math/` (submodule) | [openai/math](https://github.com/openai/math) at `25d68c07` | None |
