# The Baker–DeMarco (2013) Dynamical André–Oort Conjecture Proved in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/CPLHG.XGRGT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25558852  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25279919  
**Hexagon:** https://hexagonmath.org/2612.02814  

This repository contains the frozen manuscript (`v2`) and Lean 4 formalization companion for *The Baker–DeMarco (2013) Dynamical André–Oort Conjecture Proved in Every Dimension*.

## Summary

We prove the dynamical André–Oort conjecture of Baker and DeMarco in every dimension. An irreducible complex algebraic family of critically marked rational maps of degree $d \ge 2$ and moduli dimension $r$ contains a Zariski-dense set of postcritically finite parameters if and only if at most $r$ of its critical points are dynamically independent. When this holds and the family does not lie in the flexible Lattès locus, we obtain $r$ independent critical points such that every other wandering critical point forms a pair on a preperiodic algebraic correspondence with one of them. Over $\overline{\mathbb{Q}}$, the same condition characterizes Zariski density of parameters with arbitrarily small total critical canonical height.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/baker_demarco_dao_v2.pdf` | Frozen `v2` manuscript PDF |
| `paper/baker_demarco_dao_v2.tex` | Public LaTeX source for `v2` (with `paper/fig1_before_after_dao.pdf` and `paper/fig2_inverse_branches_exchange.pdf`) |
| `lean/` | Lean 4 formalization companion (pinned at tag [`v1.13`](https://github.com/david44hello/paper_baker-demarco-dynamical-andre-oort/tree/v1.13/lean)) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_baker-demarco-dynamical-andre-oort/tree/v1.13/lean (checked with `lake comparator` using `nanoda` 0.4.32). 7 of 18 checked statements are proved unconditionally (the interpolation and intersection-bound steps of Section 7, canonical-height existence from a one-step height bound, divisor exclusion from a uniform integral bound, and the uniform canonical-height estimate over a fixed field on the nonzero-resultant locus of Section 8 and Appendix C, and the whole-fiber avoidance and finite-fiber orbit steps of Section 10), and 11 (the degree recurrence and ramification identity of Section 3 and Appendix A, the dyadic scale-crossing estimate of Section 4, charged-curve preperiodicity of Section 7, the top-power identity of Section 8, the zero-canonical-height criterion, basis selection, volume-concavity exchange, and mark replacement of Section 9, and the pigeonhole and contraction-landing steps of Section 10) are proved from the Riemann–Hurwitz formula for the ramification identity, Northcott finiteness for the zero-height criterion, and, for the remaining nine statements, the paper's unformalized analytic, geometric, and dynamical premises established in Sections 2–10 (the homogeneous-substitution recurrence, inverse-branch scale bounds, positive-mass null-intersection orbit bounds, square-zero approximating forms, volume-concavity inequalities, equivalence-class coverage, and contraction-landing hypotheses), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, bifurcation currents, equilibrium measures, moduli spaces of rational maps, and Yuan–Zhang adelic line bundles are not formalized as stated.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization, comparator files, and documentation (`lean/`, `comparator/`): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`lean/LICENSE`](lean/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:11:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981298** (`2026-12-23 09:35:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
