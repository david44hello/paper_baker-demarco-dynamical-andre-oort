# What to read — The Baker–DeMarco dynamical André–Oort conjecture for rational maps (Lean 4)

## What is proved

The paper's Theorems A and B are **not formalized**. Their proofs rest on bifurcation currents and
pluripotential theory, equilibrium measures and Julia sets of rational maps, the moduli space of
rational maps, and the adelic line bundles and equidistribution theorems of Yuan and Zhang. Lean's
library (Mathlib) has none of these.

What is formalized are eighteen of the paper's own algebraic, combinatorial, measure-theoretic,
arithmetic and real-analytic steps. Each is stated in the abstract form in which the paper uses it. Each is one
theorem in `BakerDeMarcoDAO/Paper/Statements.lean`, named by the paper's section. The table in
[CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives, for each theorem, the place in the paper, its status and a
one-line summary.

| Section | Theorem | What it proves |
|---|---|---|
| §3 | `sec3_degree_recurrence` | `D_{n+1} ≤ d D_n + C`, `d ≥ 2` gives `D_n ≤ d^n (D_0 + C)` |
| §3 | `sec3_riemann_hurwitz_twice` | `B = B_p − 2p + 2q` from the two Riemann–Hurwitz formulas |
| §4 | `sec4_scales_crossed` | the moduli cross every dyadic annulus `2^{-k}(c, C)` for all large `k`, uniformly in the parameter |
| §7 | `sec7_interpolation` | fewer than `(l+1)^2` points lie on a nonzero polynomial of degree at most `l` in each variable |
| §7 | `sec7_intersection_bound_fails` | `l(1 + α⁻¹) < β((l+1)^2 − 1)` for all large `l` |
| §7 | `sec7_charged_curve_preperiodic` | in a finite measure space, a curve whose forward images keep mass `≥ m > 0`, any two distinct ones meeting in a null set, is preperiodic |
| §8 | `sec8_top_power_of_square_zero` | `(Σ x_i)^r = r! · Σ_{\|t\|=r} Π_{i∈t} x_i` when every `x_i^2 = 0` |
| §8 | `sec8_canonical_height` | from a one-step estimate `\|h(f x) − d h(x)\| ≤ C`: the canonical height exists, `\|ĥ − h\| ≤ C/(d−1)` and `ĥ ∘ f = d ĥ` |
| §8 | `sec8_uniform_height` | for a degree-`d` family over a fixed field with nonzero resultant: `\|h(F_s^n x) − d^n H(x)\| ≤ C(1 + h(1 : s))`, one `C` for all `s`, `x`, `n` |
| §8 | `sec8_divisor_exclusion` | a uniform bound `∫ℓ dν_n ≤ C` passes to Cesàro weak limits, so the limit gives no mass to `{ℓ = ∞}` |
| §9 | `sec9_zero_height_iff_preperiodic` | on a set with the Northcott property, `ĥ(x) = 0` exactly for preperiodic `x` |
| §9 | `sec9_basis_from_top_product` | a nonzero top power gives `r` distinct marks with nonzero product |
| §9 | `sec9_concavity_exchange` | for `r ≥ 2`, `L^r > 0`, `M·A^{r−1} > 0`, the two volume-concavity inequalities force `L^{r−1}·M > 0` |
| §9 | `sec9_mark_enters_product` | for nonempty `s` and an additive pairing `φ`, a positive `φ(L^{r−1} m)` lets `m` replace one of the chosen marks |
| §10 | `sec10_two_in_one_class` | of any `r+1` marks, one is not wandering or two are related |
| §10 | `sec10_whole_fiber_avoidance` | periodic points whose full product of forward orbits avoids a nonzero polynomial's zero set |
| §10 | `sec10_extra_orbit_finite` | an orbit lying in finite fibers over finitely many base tuples is finite |
| §10 | `sec10_landing` | a contraction of the polydisk gives a parameter where the chosen marks land on cycles and all orbits are finite |

## What is taken as given

No axiom beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) is used,
and the library `BakerDeMarcoDAO` contains no `sorry`. (`../comparator/Challenge.lean` restates the
theorems with their proofs deliberately left open: that is the comparison target.)

Every theorem is an implication: its hypotheses are part of its statement, and the theorem does not
establish them. Where a hypothesis stands for a known fact outside the paper, the status says so:

- `sec3_riemann_hurwitz_twice` takes the two Riemann–Hurwitz formulas as hypotheses (Lean's library
  has no Riemann–Hurwitz formula). Status: PROVED GIVEN the Riemann–Hurwitz formula.
- `sec9_zero_height_iff_preperiodic` takes the Northcott property of the set of points as a
  hypothesis (for points over one number field it is Northcott's theorem). Status: PROVED GIVEN
  Northcott finiteness.

The other hypotheses are explicit inputs describing the paper's own setting, among them: the one-step
height estimate in `sec8_canonical_height`; the concavity and expansion inequalities in
`sec9_concavity_exchange`; that two distinct forward images meet in a null set in
`sec7_charged_curve_preperiodic`; the uniform bound on the integrals in `sec8_divisor_exclusion`;
the contraction, inverse-branch and fiber relations in `sec10_landing`; and the symmetric, transitive
pair relation covering all wandering marks in `sec10_two_in_one_class`. The paper proves these with
the geometric and analytic tools listed above, and they are not formalized here. The height estimate
`sec8_uniform_height` is proved outright over a fixed field, from Lean's library of heights.

## How the release was checked

Definitions are in `BakerDeMarcoDAO/Defs/Core.lean` (one definition, `IsPreperiodic`). The frozen
statements are `../comparator/Challenge.lean`; their hashes are in `FROZEN_STATEMENTS_SHA256SUMS`.
`lake comparator` checks that the library proves exactly these statements with the three standard
axioms (see `../comparator/README.md`). `PrintAxioms.lean` prints the axioms of each theorem.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
