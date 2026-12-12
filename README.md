# Algebraic, Elliptic, and Lean 4 Obstructions for Five Boyer Magic-Square Enigmas

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120755.svg)](https://doi.org/10.5281/zenodo.25120755)

**Author:** Yuanhongde Wang (ORCID: [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))

This repository collects machine-checked Lean 4 obstruction proofs and computational lower bounds for five open Diophantine magic-square enigmas from Christian Boyer's *Multimagie* collection. All five general existence problems remain **open**; the theorems formalized here rule out structured subfamilies and establish verified height/spread cutoffs.

## Summary of Formalized Results (870 Lines of Zero-`sorry` Lean 4)

| Problem | Lean 4 File | Lines | Formalized Obstruction & Computational Lower Bound |
| :--- | :--- | :---: | :--- |
| **5×5 Bimagic Squares** | [`lean/Bimagic5_Descent.lean`](lean/Bimagic5_Descent.lean) | 366 | Elliptic descent (`Boyer.no_three`, `Boyer.no_paired_cross`) ruling out all associative 5×5 bimagic squares at every height; modular lattice search establishes spread ≥ 639. |
| **6×6 Magic Squares of Cubes** | [`lean/Cubes6_Paired.lean`](lean/Cubes6_Paired.lean) | 158 | Algebraic obstruction (`Paired.paired_obstruction`) excluding commuting symmetric root pairings; exhaustive modular search establishes max root ≥ 61 and magic sum ≥ 274,850. |
| **6×6 Additive-Multiplicative Magic Squares** | [`lean/AddMult6_Obstruction.lean`](lean/AddMult6_Obstruction.lean) | 94 | Factorization obstruction ruling out a class of pair factorizations; computational search excludes magic sum S ≤ 300 and verifies a 13/14-line near-solution at S = 9,072. |
| **3×3 Magic Squares of ≥ 7 Distinct Squares** | [`lean/Magic7Sq_Reduction.lean`](lean/Magic7Sq_Reduction.lean) | 107 | Reduction identities for outer-square placements; exhaustive join excludes all non-square centers ≤ 10¹⁹ (63.9B pairs) and 2-isogeny/2-descent excludes 8,201 fixed progressions in one square-center placement. |
| **3×3 Semi-Magic Squares of Cubes** | [`lean/Cubes3x3_RatioBound.lean`](lean/Cubes3x3_RatioBound.lean) | 145 | Ratio and conic-fibre reduction (`Boyer.small_ratio`, `Boyer.conic_identity`, `Boyer.marker_bound`, `Boyer.cutoff_two_million`) reducing primitive rectangles to 125m³ ≤ 216H²; graph search excludes all solutions with 8 roots ≤ 1,400,000. |

## Independent Verification

Every `.lean` file compiles cleanly against Lean 4 + Mathlib with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and all `#print axioms` checks depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

```bash
lean lean/Bimagic5_Descent.lean
lean lean/Cubes6_Paired.lean
lean lean/AddMult6_Obstruction.lean
lean lean/Magic7Sq_Reduction.lean
lean lean/Cubes3x3_RatioBound.lean
```

## License

MIT License. See [`LICENSE`](LICENSE).
