# Counterexamples to the Unimodality of Total Domination Polynomials

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24519567.svg)](https://doi.org/10.5281/zenodo.24519567)

Code and data for the paper

> Andrew MacKenzie, *Counterexamples to the Unimodality of Total Domination Polynomials* (2026). DOI: [10.5281/zenodo.24519567](https://doi.org/10.5281/zenodo.24519567).

Alikhani and Jafari conjectured that the total domination polynomial of every graph is unimodal (arXiv:1605.02222, Conjecture 2.9). The paper gives connected counterexamples. The smallest has 2,966 vertices and is not bipartite. The smallest bipartite one has 6,580 vertices and maximum degree 25. The paper proves that every graph on at most 14 vertices is unimodal, so the smallest counterexample has between 15 and 2,966 vertices. It shows that minimum degree at least log₂ n + log₂ log₂ n + 1 forces a mode at ⌈n/2⌉, which is sharp up to an additive constant. Using Latheeshkumar's prism identity and Chalmers's Lean library, it also gives graphs of maximum degree at most 10,887 with arbitrarily many deep valleys.

Lean 4 checks the analytic counterexample, the 22,601-, 25,423-, 6,580-, 6,685-, and 6,790-vertex counterexamples, the degree threshold, unimodality through order 12, and the many-valley construction. The proofs use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Exact computations outside Lean check the 2,966-vertex graph and orders 13 and 14.

## Layout

- `paper/`: Typst source, bibliography, PDF, and figures.
- `lean/`: a proof in plain Lean, with no dependencies, that the graph of Theorem A is not unimodal. `AlikhaniJafari.lean` is the same proof as a single file.
- `mathlib/`: the Mathlib formalization. [mathlib/README.md](mathlib/README.md) lists the theorem names and build commands.
- `verification/`: independent checks.
  - `verify_rational.py` and `verify_margins.py` check the bounds for Theorem A.
  - `graph_exact.py`, `audit_ntt.py`, and `independent_check.py` recompute the coefficients of the 22,601- and 25,423-vertex graphs.
  - `layered/` has the edge lists, certificates, and checker for the 6,580-, 6,685-, and 6,790-vertex graphs.
  - `shared/` has the edge lists, certificates, verifier, and independent audit for the 2,966-vertex graph and the 2,972-vertex graph it is derived from. See [verification/shared/README.md](verification/shared/README.md).
  - `small/` has the exhaustive search through order 12, and the proof (`PROOF.md`) and verifier for orders 13 and 14. See [verification/small/README.md](verification/small/README.md).

## Building

Both Lean projects use Lean 4.19.0; `mathlib/` uses Mathlib `c44e0c8`.

Plain Lean proof:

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

Python checks for the 2,966-vertex graph (Python 3.12 and `python-flint` 0.9.0 for the verifier, NumPy for the audit):

```sh
cd verification/shared
python3 certify_shared.py candidate_2966.json
python3 audit_independent.py graph_2966.edgelist polynomial_2966.txt.gz certificate_2966.json
```

Orders 13 and 14 (a C17 compiler, Python 3, and nauty's `geng`):

```sh
verification/small/run_13_14.sh
```

Paper (Typst 0.15 or later):

```sh
cd paper
typst compile main.typ main.pdf
```

## License

The code is released under the [MIT License](LICENSE). The paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
