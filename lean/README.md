# The Baker–DeMarco dynamical André–Oort conjecture for rational maps — Lean 4

This folder proves in Lean 4 eighteen of the paper's own algebraic, combinatorial, measure-theoretic,
arithmetic and real-analytic steps: the degree recurrence and the Riemann–Hurwitz count of §3, the crossing of dyadic scales
of §4, the interpolation, the intersection bound and the preperiodicity of a charged curve of §7, the top
power of square-zero classes, the canonical height, its height estimate uniform in the parameter and the
exclusion of a charge on a divisor of §8, the height criterion for preperiodicity, the
basis from a top product and the exchange of a mark of §9, and the class count, the choice of periodic points,
the finiteness of the extra orbits and the landing at a fixed point of §10. Only Lean's three standard axioms are used. Statements with
explicit premises prove implications and do not establish those premises. Theorems A and B themselves are not
formalized: they need bifurcation currents, equilibrium measures, the moduli space of rational maps and adelic
line bundles, which Lean's library does not provide.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
(some list fewer).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
