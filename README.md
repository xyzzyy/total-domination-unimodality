# Counterexamples to the Unimodality of Total Domination Polynomials

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24519568.svg)](https://doi.org/10.5281/zenodo.24519568)

Accompanying formalization, exact verification scripts, and coefficient certificates for:

> Andrew MacKenzie, *Counterexamples to the Unimodality of Total Domination Polynomials* (2026). Preprint DOI (v1): [10.5281/zenodo.24519568](https://doi.org/10.5281/zenodo.24519568).

This repository contains the **v2 revision** of the paper disproving Conjecture 2.9 of Alikhani and Jafari (arXiv:1605.02222; *J. Discrete Math. Sci. Cryptogr.* 23(4), 2020) by constructing explicit connected bipartite graphs whose total domination polynomials fail to be unimodal, determining the sharp minimum-degree scale for a central mode, and excluding all counterexamples through order 12.

## What is new in this revision

- **Theorem A (exact margin in Lean 4):** Preserves the elementary analytic counterexample on 4,094,226,002 vertices and formally verifies the exact $2^{-68}$ valley margin at the manuscript's exact indices (`AnalyticCounterexample.lean`).
- **Theorem B(i) (full-support strict bimodality in Lean 4):** Formalizes the transfer-matrix trace, exact six turning-point counts, and strict bimodality across all 21,631 / 24,332 adjacent support pairs for $G_1$ ($n = 22{,}601$) and $G_2$ ($n = 25{,}423$) (`RingCounterexampleG1.lean`, `RingCounterexampleG2.lean`).
- **Theorem B(ii) (three hub-free layered counterexamples):** Adds three much smaller low-degree counterexamples on **6,580**, **6,685**, and **6,790** vertices ($\Delta = 25, 26, 27$), verified both by dual FLINT recurrences (`verification/layered/`) and in Lean 4 (`LayeredCounterexamples.lean`).
- **Theorem C (sharp central-mode degree threshold):** Proves that $\delta \ge \log_2 n + \log_2 \log_2 n + 1$ guarantees unimodality with a mode at $\lceil n/2 \rceil$ for all $n \ge 4$ and is sharp up to an additive constant (adapting the ordinary-domination method of Evidence Press, DOI `10.5281/zenodo.24511988`), formally verified in `CentralMode.lean` and `CentralModeSharpness.lean`.
- **Theorem D (exclusion of all orders $\le 12$):** Excludes every graph through order 12 (including disconnected graphs and graphs with isolated vertices), both via an independent `nauty`/C exhaustive check (`verification/small/`) and via a complete Lean 4 / Mathlib proof (`SmallOrderUnimodality.lean`), placing the minimum counterexample order in $[13, 6580]$.

- **Additional Lean result (arbitrarily many deep valleys):** Uses Chalmers’s two-phase components and Latheeshkumar’s prism identity to give connected bipartite witnesses of maximum degree at most 10,887. Lean verifies the coefficient comparisons in `ManyPeaks.lean`.

## Contents

- `paper/` — Typst source (`main.typ`), bibliography (`refs.bib`), compiled PDF (`main.pdf`), and SVG figures (`construction.svg`, `valley_plot.svg`, `layered_valleys.svg`).
- `lean/` — Zero-dependency Lean 4 (v4.19.0) proof of non-unimodality on $G(18000, 210, 359)$, provided both as a modular Lake project (`AJ/`) and as a single self-contained file (`AlikhaniJafari.lean`).
- `mathlib/` — Complete Lean v4.19.0 formalization with Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` of Theorems A, B(i), B(ii), C, and D. Every exported theorem depends only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`. See [mathlib/README.md](mathlib/README.md) for theorem names and build commands.
- `verification/` — Independent computational checks:
  - `verify_rational.py`, `verify_margins.py` — Exact rational and 60-digit checks of Theorem A.
  - `graph_exact.py`, `audit_ntt.py`, `independent_check.py`, `cert_22601.json`, `cert_25423.json`, `plot_valley.py` — Dual FLINT, modular NTT, and CRT checks for $G_1$ and $G_2$.
  - `layered/` — Parameters, edge lists, exact coefficients, valley plot generator (`plot_layered_valleys.py`), and dual FLINT verification (`certify_mixed_trim.py`) for the 6,580-, 6,685-, and 6,790-vertex layered graphs.
  - `small/` — Exhaustive `nauty`/`geng` check through order 11 and direct order-12 enumeration (`verification/small/README.md`).

## Quick Reproduction

### 1. Standalone Lean 4 proof (zero external dependencies)

Requires Lean `v4.19.0` (e.g., via `elan`):

```sh
cd lean
lean AlikhaniJafari.lean
lake build
```

For the full Mathlib formalization, including the archive fetch for the many-peaks proof, see [mathlib/README.md](mathlib/README.md).

### 2. Independent Python / FLINT checks

Theorem A (standard library only):

```sh
cd verification
python3 verify_rational.py
python3 verify_margins.py
```

Theorem B(i) (pure Python + NumPy, plus optional `python-flint`):

```sh
cd verification
python3 audit_ntt.py
python3 independent_check.py cert_22601.json cert_25423.json
python3 graph_exact.py 156 2 9 2 969 11843 11858 11888 cert_22601.json
python3 graph_exact.py 117 3 6 2 1090 13299 13356 13380 cert_25423.json
```

Theorem B(ii) (requires Python 3.11+ and `python-flint`):

```sh
cd verification/layered
for n in 6580 6685 6790; do
  python3 certify_mixed_trim.py "candidate_$n.json" --out reproduced || exit 1
  cmp "cert_$n.json" "reproduced/cert_$n.json" || exit 1
  cmp "graph_$n.edgelist" "reproduced/graph_$n.edgelist" || exit 1
done
```

### 3. Compile the paper

Requires Typst 0.15+:

```sh
cd paper
typst compile main.typ main.pdf
```

## License

The code in this repository (Lean sources, Python verification scripts, and build files) is released under the [MIT License](LICENSE). The manuscript in `paper/` is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
