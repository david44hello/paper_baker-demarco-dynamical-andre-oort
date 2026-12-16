# The Baker–DeMarco (2013) Dynamical André–Oort Conjecture Proved in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.13` (December 16, 2026)  
**Preprint Archive (Zenodo Concept DOI):** [10.5281/zenodo.25279919](https://doi.org/10.5281/zenodo.25279919)  
**HexagonMath Preprint:** [hexagon:2612.02814](https://hexagonmath.org/2612.02814)

This repository contains the frozen manuscript (`v1.13`) and Lean 4 formalization companion for *The Baker–DeMarco (2013) Dynamical André–Oort Conjecture Proved in Every Dimension*.

## Summary

We prove the dynamical André–Oort conjecture of Baker and DeMarco in every dimension. An irreducible complex algebraic family of critically marked rational maps of degree $d \ge 2$ and moduli dimension $r$ contains a Zariski-dense set of postcritically finite parameters if and only if at most $r$ of its critical points are dynamically independent. When this holds and the family does not lie in the flexible Lattès locus, we obtain $r$ independent critical points such that every other wandering critical point forms a pair on a preperiodic algebraic correspondence with one of them. Over $\overline{\mathbb{Q}}$, the same condition characterizes Zariski density of parameters with arbitrarily small total critical canonical height.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/baker_demarco_dao_v1.13.pdf` | Frozen `v1.13` manuscript PDF (23 pages) |
| `paper/baker_demarco_dao_v1.13.tex` | Public LaTeX source for `v1.13` (with `paper/fig1_before_after_dao.pdf` and `paper/fig2_inverse_branches_exchange.pdf`) |
| `lean/` | Lean 4 formalization companion (start with [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, and repository metadata |

## Lean 4 Verification Scope & Section Crosswalk (`v1.13`)

In `lean/`, we verify eighteen algebraic, combinatorial, measure-theoretic, arithmetic, and real-analytic steps of the proofs using only Lean's standard axioms (sixteen proved unconditionally and two proved given the Riemann–Hurwitz formula and Northcott finiteness), checked with `lake comparator` using `nanoda 0.4.32`. Theorems A and B themselves remain outside the formalization, as Lean's library lacks bifurcation currents, equilibrium measures, the moduli space of rational maps, and adelic line bundles.

**Section crosswalk (`lean/CLAIM_MAP.tsv` -> `v1.13`):**
- Sections 3, 4, 7, 8, 9, and 10 keep the exact same section numbers in `v1.13` (`sec3_*`, `sec4_*`, `sec7_*`, `sec8_*`, `sec9_*`, `sec10_*`).
- The full proof of the §3 degree and ramification estimates (`sec3_degree_recurrence`, `sec3_riemann_hurwitz_twice`) sits in **Appendix A**.
- The uniform height proof for §8 (`sec8_uniform_height`) sits in **Appendix C**.

To build and verify the Lean 4 companion locally:

```bash
cd lean
lake build && lake env lean PrintAxioms.lean
```

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization, comparator files, and documentation (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`lean/LICENSE`](lean/LICENSE).
