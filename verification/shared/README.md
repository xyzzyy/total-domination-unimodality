# Shared-gate counterexample

This directory checks the graph S of Theorem B(iii) and the graph from which it is derived.

| Vertices | Edges | Max degree | Peak, valley, peak | Left peak / valley | Right peak / valley |
| ---: | ---: | ---: | :--- | ---: | ---: |
| 2,966 | 5,629 | 301 | (1,612, 1,617, 1,620) | 1.000099497227777385 | 1.000033043576002833 |
| 2,972 | 5,641 | 301 | (1,614, 1,619, 1,624) | 1.000090406073538068 | 1.000158411369234295 |

Both graphs are simple, connected, and not bipartite, with minimum degree 1. Each coefficient sequence has support [211, n], no equal adjacent nonzero entries, and exactly two local maxima, at the outer degrees in the table. Section 4.3 of the paper describes the construction. The 2,972-vertex graph uses the same profile in every layer, and S changes three cells of layer 0.

## Files

- `candidate_<n>.json`: construction parameters. `width` and `length` give the 5 cells and 6 layers. `offsets` lists the bridge targets of the 7 B roots of a cell as pairs `[ago, delta]`, where `ago` is 0 for the current layer and 1 for the previous layer and `delta` is the cell offset. `gate_masks` lists the eight four-cycles of a cell in pairs of bit masks over the B roots. `changed_row` gives the cells of layer 0 that differ.
- `graph_<n>.edgelist`: the edge list, one edge `u v` per line with `u < v`. Vertex 0 is the hub and vertex 1 is its leaf.
- `certificate_<n>.json`: graph properties, SHA-256 hashes of the edge list and of the uncompressed coefficient file, the support, the turning points, and the valley coefficients with exact ratios.
- `polynomial_<n>.txt.gz`: all coefficients, one decimal integer per line, starting at degree 0.
- `certify_shared.py` and `verification_common.py`: the verifier.
- `audit_independent.py`: an independent audit that reads only the edge list, the coefficient file, and the valley degrees in the certificate.
- `certify_<n>.log` and `audit_<n>.log`: output of the runs.

## Verifier

`certify_shared.py` builds the graph from the parameters and checks that the result equals the saved edge list. It then checks that the graph is simple and connected, and computes the total domination polynomial in two ways.

1. The A-root count records which A bundles are incomplete in each layer. An incomplete bundle forces every B root that has a bridge to it. The count builds the 32 × 32 transfer matrices from the parameters, sums each four-cycle side as `(1+x)^2` or `(1+x)^2 - 1`, and takes the trace.
2. The B-root count reads the edge list, recovers the hub, the bridges, and the four-cycles, and enumerates the local B selections. It records which A bundles the omitted B roots force to be full, and computes the trace by matrix products, with a separate matrix for the changed layer.

The two polynomials must agree in every degree. Both counts are also compared with direct subset enumeration on four small graphs of the same family, of orders 18, 19, 20, and 22. The order-19 graph has a changed layer. The verifier then writes the certificate and the coefficient file. Rerunning it reproduces the saved files byte for byte.

```sh
python3 certify_shared.py candidate_2966.json
python3 certify_shared.py candidate_2972.json
git diff --exit-code .
```

Add `--generate` to rewrite the edge list from the parameters. The verifier needs Python 3.12 and `python-flint` 0.9.0. Each run takes about 30 seconds.

## Independent audit

`audit_independent.py` imports no other code from this repository. It treats total domination as a monotone formula with one clause per vertex, forces the neighbors of leaves, handles the hub's own clause by inclusion–exclusion, merges interchangeable variables, and evaluates the polynomial by min-degree variable elimination at a random point modulo a prime. It compares the result with the claimed coefficients evaluated at the same point, for three random points modulo each of four primes. Before that, it checks the same engine against direct subset counts on 300 random small graphs. Finally, it checks the valley coefficients in the certificate against the coefficient file.

```sh
python3 audit_independent.py graph_2966.edgelist polynomial_2966.txt.gz certificate_2966.json
python3 audit_independent.py graph_2972.edgelist polynomial_2972.txt.gz certificate_2972.json
```

The audit needs NumPy and takes about 10 seconds. Each test draws x from 2 to p − 2. The claimed polynomial minus the true one has degree at most n. If this difference is nonzero modulo p, one test misses it with probability at most n/(p − 3), which is 2,966/(p − 3) for S. An error whose coefficients are all divisible by p is zero modulo p, so that prime cannot detect it.

The 2,966-vertex graph is not checked in Lean.
