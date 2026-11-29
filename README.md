# Counterexamples to the Unimodality of Total Domination Polynomials

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24519568.svg)](https://doi.org/10.5281/zenodo.24519568)

Code and data for the paper

> Andrew MacKenzie, *Counterexamples to the Unimodality of Total Domination Polynomials* (2026). DOI of v1: [10.5281/zenodo.24519568](https://doi.org/10.5281/zenodo.24519568).

Alikhani and Jafari conjectured that the total domination polynomial of every graph is unimodal (arXiv:1605.02222, Conjecture 2.9). The paper gives connected bipartite counterexamples. The smallest has 6,580 vertices. The paper also proves that every graph on at most 12 vertices is unimodal, and that minimum degree at least log₂ n + log₂ log₂ n + 1 forces a mode at ⌈n/2⌉, which is sharp up to an additive constant.

All of these results are checked in Lean 4. The proofs use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Changes since v1

- Three smaller counterexamples, on 6,580, 6,685, and 6,790 vertices.
- Unimodality for all graphs on at most 12 vertices.
- The minimum-degree threshold for a central mode.
- Bounded-degree graphs with arbitrarily many deep valleys, using Latheeshkumar's prism identity and Chalmers's Lean library.
- Lean proofs of every result, including the exact coefficients of all five explicit graphs and the 2⁻⁶⁸ margin of Theorem A.
- Both Lean projects now use Lean 4.19.0 and Mathlib `c44e0c8`.

## Layout

- `paper/`: Typst source, bibliography, PDF, and figures.
- `lean/`: the v1 proof, in plain Lean with no dependencies, that the graph of Theorem A is not unimodal. `AlikhaniJafari.lean` is the same proof as a single file.
- `mathlib/`: the Mathlib formalization of every result. [mathlib/README.md](mathlib/README.md) lists the theorem names and build commands.
- `verification/`: independent Python checks.
  - `verify_rational.py` and `verify_margins.py` check the bounds for Theorem A.
  - `graph_exact.py`, `audit_ntt.py`, and `independent_check.py` recompute the coefficients of the 22,601- and 25,423-vertex graphs.
  - `layered/` has the edge lists, certificates, and checker for the layered graphs.
  - `small/` has the exhaustive search through order 12.

## Building

Plain Lean proof (Lean 4.19.0):

```sh
cd lean
lean AlikhaniJafari.lean
lake build
```

For the Mathlib proofs, see [mathlib/README.md](mathlib/README.md).

Python checks for Theorem A (standard library only):

```sh
cd verification
python3 verify_rational.py
python3 verify_margins.py
```

Python checks for the 22,601- and 25,423-vertex graphs (NumPy, and `python-flint` for `graph_exact.py`):

```sh
cd verification
python3 audit_ntt.py
python3 independent_check.py cert_22601.json cert_25423.json
python3 graph_exact.py 156 2 9 2 969 11843 11858 11888 cert_22601.json
python3 graph_exact.py 117 3 6 2 1090 13299 13356 13380 cert_25423.json
```

Python checks for the layered graphs (Python 3.11 or later and `python-flint`):

```sh
cd verification/layered
for n in 6580 6685 6790; do
  python3 certify_mixed_trim.py "candidate_$n.json" --out reproduced || exit 1
  cmp "cert_$n.json" "reproduced/cert_$n.json" || exit 1
  cmp "graph_$n.edgelist" "reproduced/graph_$n.edgelist" || exit 1
done
```

Paper (Typst 0.15 or later):

```sh
cd paper
typst compile main.typ main.pdf
```

## License

The code is released under the [MIT License](LICENSE). The paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
