# ARXC-30163: Pure Lean 4 Formalization of Conjecture 8.4 (`Ct3r2`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24758197.svg)](https://doi.org/10.5281/zenodo.24758197)
[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxc-30163-conjecture84-threshold-games/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxc-30163-conjecture84-threshold-games/actions/workflows/verify.yml)
[![Unsolved Science PR #3972](https://img.shields.io/badge/unsolved--science-PR%20%233972-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3972)

- **Zenodo Archive (v1.0.1):** [https://doi.org/10.5281/zenodo.24758197](https://doi.org/10.5281/zenodo.24758197) ([Record 24758197](https://zenodo.org/records/24758197))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24758196](https://doi.org/10.5281/zenodo.24758196)
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#3972`](https://github.com/Okidoki9903/unsolved-science/pull/3972)

Standalone zero-import **Lean 4.36.0** formal proof (core library only, no Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of **Conjecture 8.4 (`Ct3r2`)** from Freixas, Freixas, and Kurz, *"Characterization of threshold functions: state of the art, some new contributions and open problems"* ([arXiv:1603.00329v2](https://arxiv.org/abs/1603.00329v2)).

## Main Formal Theorems

In [`ARXC30163Conjecture84.lean`](ARXC30163Conjecture84.lean) (namespace `ARXC30163C84`):

- **`conjecture_8_4_part1`**:
  `ValidT3R2 n m1 m2 → (Weighted n m1 m2 ↔ PlayerTradeRobust n m1 m2 3)`
- **`conjecture_8_4_part2`**:
  `ValidT3R2 n m1 m2 → ((PlayerTradeRobust n m1 m2 2 ∧ ¬ PlayerTradeRobust n m1 m2 3) ↔ (InFamily1 n m1 m2 ∨ InFamily2 n m1 m2))`
- **`conjecture_8_4_complete`**:
  Conjunction of both parts under `ValidT3R2 n m1 m2`.
- **`classification_2TR`**:
  `ValidT3R2 n m1 m2 → PlayerTradeRobust n m1 m2 2 → Weighted n m1 m2 ∨ InFamily1 n m1 m2 ∨ InFamily2 n m1 m2`.

## Repository Contents

- [`ARXC30163Conjecture84.lean`](ARXC30163Conjecture84.lean) — Standalone zero-import Lean 4.36.0 proof (`9,102` lines, `565,703` bytes)
- [`verify_conjecture84.py`](verify_conjecture84.py) — Pure-stdlib exact integer/rational verification script
- [`trace_report.json`](trace_report.json) — Machine-generated report (`all_criteria_passed: true`)
- [`paper/ARXC30163_Conjecture84.md`](paper/ARXC30163_Conjecture84.md) — Proof architecture and mathematical writeup
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — CI workflow (`Verify Lean 4 Proof & Adversarial Traces`)
- [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE) (MIT)

## Verification

```bash
# 1. Verify standalone Lean 4.36.0 proof (0 errors, 0 warnings, standard axioms only)
lean ARXC30163Conjecture84.lean

# 2. Run pure-stdlib exact rational & exhaustive Python verifier
python3 verify_conjecture84.py
```

Observed results in `trace_report.json`:
- Exhaustive `ValidT3R2` check for `N ≤ 13`: **136,962 / 136,962** passed
- Canonical `InFamily1 ∪ InFamily2` counts (`N = 10..17`): **`0, 2, 5, 9, 14, 22, 32, 44`** (all **128** instances + 3-trade certificates verified)
- Adversarial & boundary stress tests: **17 / 17** passed
