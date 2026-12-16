-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Defs.Core
import BakerDeMarcoDAO.Proofs.UniformHeight
import BakerDeMarcoDAO.Proofs.Contraction
import BakerDeMarcoDAO.Proofs.Exclusion
import BakerDeMarcoDAO.Proofs.Heights
import BakerDeMarcoDAO.Proofs.Products
import BakerDeMarcoDAO.Proofs.Analysis
import BakerDeMarcoDAO.Proofs.Elementary
import BakerDeMarcoDAO.Proofs.Interpolation
import BakerDeMarcoDAO.Proofs.Classes
import BakerDeMarcoDAO.Proofs.Cycles
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.Height.MvPolynomial

/-!
# The formalized claims of "The Baker–DeMarco dynamical André–Oort conjecture for rational maps"

One theorem per formalized claim, named by the paper's section. The paper's Theorems A and B rest
on bifurcation currents and pluripotential theory, equilibrium measures and Julia sets of rational
maps, the moduli space of rational maps, and the adelic line bundles and equidistribution theorems
of Yuan and Zhang. Lean's library (Mathlib) lacks these areas, so Theorems A and B are not
formalized. What is formalized here are the paper's own algebraic, combinatorial, measure-theoretic
and real-analytic steps, each stated in the abstract form in which the paper uses it.
-/

@[expose] public section

namespace BakerDeMarcoDAO

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ## §3 Orbit graphs and their branch divisors -/

/-- §3, "Algebraic bounds": each coordinate map is given by polynomials of degree `O(N)`,
`N = d^n`, "by the recurrence `D_{n+1} ≤ d D_n + C` obtained from homogeneous substitution". -/
theorem sec3_degree_recurrence (d C : ℕ) (hd : 2 ≤ d) (D : ℕ → ℕ)
    (hrec : ∀ n, D (n + 1) ≤ d * D n + C) (n : ℕ) :
    D n ≤ d ^ n * (D 0 + C) := by
  exact sec3_degree_recurrence_proved d C hd D hrec n

/-- §3, display after "Applying Riemann–Hurwitz twice": if a slice with total Euler
characteristic `χ` maps by the auxiliary pencil (total degree `p`, total ramification `B_p`) and by
the original covering (degree `q`, total ramification `B`), both onto `P^1`, then
`B = B_p - 2p + 2q`. The two Riemann–Hurwitz formulas are the hypotheses. -/
theorem sec3_riemann_hurwitz_twice (χ p Bp q B : ℤ)
    (hpencil : χ = 2 * p - Bp) (horig : χ = 2 * q - B) :
    B = Bp - 2 * p + 2 * q := by
  exact sec3_riemann_hurwitz_twice_proved χ p Bp q B hpencil horig

/-! ## §4 Inverse branches at independent scales -/

/-- §4, "Averaging scales": "For suitable constants `0 < c < C` and every sufficiently large
integer `k`, `J(f_s) ∩ 2^{-k}{c < |z| < C} ≠ ∅` for `s ∈ K`." For each parameter `s` (of an
arbitrary index set standing for `K`), `x s j` is the modulus of the `j`-th image of the second
repelling point under the contracting inverse branch: it tends to zero, starts at least `b > 0`
(the second point stays a fixed distance from zero on `K`), and successive ratios are at least
`a₀ > 0`. When `C/c > 1/a₀`, for every sufficiently large `k`, uniformly in `s`, some `x s j` lies
in `2^{-k} (c, C)`. -/
theorem sec4_scales_crossed {ι : Type*} (x : ι → ℕ → ℝ) (a₀ b c C : ℝ) (hb : 0 < b)
    (hx0 : ∀ s, b ≤ x s 0) (hlim : ∀ s, Tendsto (x s) atTop (𝓝 0)) (ha₀ : 0 < a₀)
    (hratio : ∀ s j, a₀ * x s j ≤ x s (j + 1)) (hc : 0 < c) (hcC : c < a₀ * C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s, ∃ j, c * (2 : ℝ)⁻¹ ^ k < x s j ∧ x s j < C * (2 : ℝ)⁻¹ ^ k := by
  exact sec4_scales_crossed_proved x a₀ b c C hb hx0 hlim ha₀ hratio hc hcC

/-! ## §7 From a local symmetry to an algebraic curve -/

/-- §7, "Algebraicity by intersection": through any `(l+1)^2 - 1` points of an affine chart of
`P^1 × P^1` passes a nonzero form of bidegree `(l, l)`, i.e. a nonzero polynomial of degree at
most `l` in each variable ("There are `(l+1)^2` coefficients"). Stated for any field and fewer than
`(l+1)^2` points. -/
theorem sec7_interpolation {K : Type*} [Field K] (l : ℕ) (pts : Finset (Fin 2 → K))
    (hcard : pts.card < (l + 1) ^ 2) :
    ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F ∈ MvPolynomial.restrictDegree (Fin 2) K l ∧
      ∀ z ∈ pts, MvPolynomial.eval z F = 0 := by
  exact sec7_interpolation_proved l pts hcard

/-- §7, display `β((l+1)^2 - 1) ≤ l(1 + α⁻¹)`: "an impossibility for large `l`": the reverse
strict inequality holds for every sufficiently large `l`. -/
theorem sec7_intersection_bound_fails (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, (l : ℝ) * (1 + α⁻¹) < β * (((l : ℝ) + 1) ^ 2 - 1) := by
  exact sec7_intersection_bound_fails_proved α β hα hβ

/-- §7, last paragraph: "an irreducible algebraic curve charged by `ν_s` must be preperiodic.
Each forward image has at least the same positive mass, and distinct curves meet in finite sets of
mass zero by the atomless marginals." Abstractly: under a finite measure, if every forward image
`F^[n] C` is measurable with mass at least `m > 0`, and two distinct forward images meet in a null
set, then `C` is preperiodic for the image map `F`. -/
theorem sec7_charged_curve_preperiodic {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : Set α → Set α) (C : Set α) (m : ENNReal) (hm : m ≠ 0)
    (hmeas : ∀ n, MeasurableSet (F^[n] C)) (hmass : ∀ n, m ≤ μ (F^[n] C))
    (hdisj : ∀ i j, F^[i] C ≠ F^[j] C → μ (F^[i] C ∩ F^[j] C) = 0) :
    IsPreperiodic F C := by
  exact sec7_charged_curve_preperiodic_proved μ F C m hm hmeas hmass hdisj

/-! ## §8 Arithmetic exclusion of the charged curves -/

/-- §8: "Here the top power of the sum is `r!` times the mixed product, since the individual
currents square to zero" (used again in §9). In any commutative semiring, if each `x i` squares to
zero then `(∑ x i)^r = r! • ∑_{|t| = r} ∏_{i ∈ t} x i`. -/
theorem sec8_top_power_of_square_zero {R ι : Type*} [CommSemiring R] (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, x i ^ 2 = 0) (r : ℕ) :
    (∑ i ∈ s, x i) ^ r = r.factorial • ∑ t ∈ s.powersetCard r, ∏ i ∈ t, x i := by
  exact sec8_top_power_of_square_zero_proved s x hx r

/-- §8 (lower one-step height estimate, then "telescoping gives the comparison with canonical
height"): if `|h(f x) - d h(x)| ≤ C` with `d > 1`, then `d^{-n} h(f^n x)` converges to a function
`ĥ` with `|ĥ - h| ≤ C/(d-1)` and `ĥ ∘ f = d ĥ`. -/
theorem sec8_canonical_height {X : Type*} (f : X → X) (h : X → ℝ) (d C : ℝ) (hd : 1 < d)
    (hC : ∀ x, |h (f x) - d * h x| ≤ C) :
    ∃ hhat : X → ℝ, (∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / d ^ n) atTop (𝓝 (hhat x))) ∧
      (∀ x, |hhat x - h x| ≤ C / (d - 1)) ∧ (∀ x, hhat (f x) = d * hhat x) := by
  exact sec8_canonical_height_proved f h d C hd hC

/-- §8: "Equidistribution and lower semicontinuity give `∫ ℓ dν_n ≤ C''` independently of `n` …
The same holds in the Cesàro limit by lower semicontinuity again. This excludes any charge on the
chosen divisor." Abstractly, after normalizing by the common finite mass: if `ℓ ≥ 0` is lower
semicontinuous (the logarithmic proximity to the divisor, infinite exactly on it), every `ν n` has
`∫ ℓ dν n ≤ C < ∞`, and the Cesàro averages `σ k` of the first `M k` measures converge weakly to
`μ`, then `∫ ℓ dμ ≤ C` and `μ` gives no mass to `{ℓ = ∞}`. The uniform bound itself (product formula
and equidistribution) is a hypothesis. -/
theorem sec8_divisor_exclusion {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (ν σ : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω) (M : ℕ → ℕ)
    (havg : ∀ k, (σ k : Measure Ω) =
      (M k : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (M k), (ν n : Measure Ω))
    (hlim : Tendsto σ atTop (𝓝 μ))
    (ℓ : Ω → ℝ≥0∞) (hl : LowerSemicontinuous ℓ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ n, (∫⁻ x, ℓ x ∂(ν n : Measure Ω)) ≤ C) :
    (∫⁻ x, ℓ x ∂(μ : Measure Ω)) ≤ C ∧ (μ : Measure Ω) {x | ℓ x = ∞} = 0 := by
  exact sec8_divisor_exclusion_proved ν σ μ M havg hlim ℓ hl C hC hbound

/-- §8: "For `x = f_s^n(a(s))` one has `h(x) ≤ d^n ĥ_{f_s}(a(s)) + C'(1 + h(s))` … To see
uniformity, the coefficients of the lift have projective height `O(1 + h(s))`. For the lower one-step
height estimate express both pure powers of degree `2d - 1` through the two degree-`d` forms …
using the adjugate of the Sylvester matrix and the common resultant … telescoping gives the
comparison with canonical height." On an affine chart of the parameters `s : I → K`, over a fixed
field `K` with its admissible places, a family of degree-`d` maps `F_s = (P_s, Q_s)` homogenized
from `P, Q` has, at every `s` with nonzero resultant, a canonical height `H` with `H ∘ F_s = d H`
and `|h(F_s^n x) - d^n H(x)| ≤ C (1 + h(1 : s))`, with one constant `C` for all `s`, `x`, `n`. -/
theorem sec8_uniform_height {K I : Type*} [Field K] [Height.AdmissibleAbsValues K] [Fintype I]
    (P Q : Polynomial (MvPolynomial I K)) (d : ℕ)
    (hd : 2 ≤ d) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : I → K, MvPolynomial.eval s (P.resultant Q d d) ≠ 0 →
      let F := fun (x : Fin 2 → K) (i : Fin 2) => MvPolynomial.eval x
        (MvPolynomial.map (MvPolynomial.eval s) (![P.homogenize d, Q.homogenize d] i))
      ∃ H : (Fin 2 → K) → ℝ, (∀ x, Tendsto (fun n : ℕ =>
          Height.logHeight (F^[n] x) / (d : ℝ) ^ n) atTop (𝓝 (H x))) ∧
        (∀ x, H (F x) = (d : ℝ) * H x) ∧
        ∀ x n, |Height.logHeight (F^[n] x) - (d : ℝ) ^ n * H x| ≤
          C * (1 + Height.logHeight (fun i : Option I => i.elim 1 s)) := by
  exact sec8_uniform_height_proved P Q d hd hp hq

/-! ## §9 Choosing the critical points -/

/-- §9: "for a fixed algebraic map and point, zero canonical height is equivalent to
preperiodicity, by bounded naive heights in one number field and Northcott finiteness". Here `S`
is a forward-invariant set of points (those over one number field) on which the naive height `h`
has the Northcott property, `|h(f y) - d h(y)| ≤ C`, and `ĥ` is the canonical height. -/
theorem sec9_zero_height_iff_preperiodic {X : Type*} (f : X → X) (h hhat : X → ℝ) (d C : ℝ)
    (hd : 1 < d) (hC : ∀ y, |h (f y) - d * h y| ≤ C)
    (hlim : ∀ y, Tendsto (fun n : ℕ => h (f^[n] y) / d ^ n) atTop (𝓝 (hhat y)))
    (S : Set X) (hS : ∀ y ∈ S, f y ∈ S) (hN : ∀ B : ℝ, {y | y ∈ S ∧ h y ≤ B}.Finite)
    (x : X) (hx : x ∈ S) :
    hhat x = 0 ↔ IsPreperiodic f x := by
  exact sec9_zero_height_iff_preperiodic_proved f h hhat d C hd hC hlim S hS hN x hx

/-- §9, "A basis from a top product": "By the vanishing of the squares we may choose `r`
distinct marks `c_1, …, c_r` with nonzero product." In any commutative semiring: if each `x i`
squares to zero and `(∑ x i)^r ≠ 0`, some `r` distinct indices have nonzero product. -/
theorem sec9_basis_from_top_product {R ι : Type*} [CommSemiring R] (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, x i ^ 2 = 0) (r : ℕ) (hne : (∑ i ∈ s, x i) ^ r ≠ 0) :
    ∃ t ⊆ s, t.card = r ∧ ∏ i ∈ t, x i ≠ 0 := by
  exact sec9_basis_from_top_product_proved s x hx r hne

/-- §9, "Every wandering mark can enter the product", the volume-concavity step: with
`L^r > 0`, `M·A^{r-1} > 0`, `L^{r-1}·M ≥ 0`, multilinearity `L^{r-1}·(M + εA) = L^{r-1}·M +
ε L^{r-1}·A`, the concavity inequality `L^{r-1}·B ≥ (L^r)^{(r-1)/r} (B^r)^{1/r}` and the expansion
bound `B^r ≥ r ε^{r-1} M·A^{r-1}` for `B = M + εA` and every rational `ε > 0`, one has
`L^{r-1}·M > 0` ("If `L^{r-1}·M = 0` the left side is `O(ε)`, impossible"). -/
theorem sec9_concavity_exchange (r : ℕ) (hr : 2 ≤ r) (Lr MA LM LA : ℝ) (Bpow : ℚ → ℝ)
    (hLr : 0 < Lr) (hMA : 0 < MA) (hLM : 0 ≤ LM)
    (hconc : ∀ ε : ℚ, 0 < ε →
      Lr ^ (((r : ℝ) - 1) / r) * Bpow ε ^ ((1 : ℝ) / r) ≤ LM + (ε : ℝ) * LA)
    (hexp : ∀ ε : ℚ, 0 < ε → (r : ℝ) * (ε : ℝ) ^ (r - 1) * MA ≤ Bpow ε) :
    0 < LM := by
  exact sec9_concavity_exchange_proved r hr Lr MA LM LA Bpow hLr hMA hLM hconc hexp

/-- §9, last sentence: "Expanding the resulting positive intersection by the mass formula and
deleting repeated factors gives the claim." With `L = ∑_{i ∈ s} x i` the sum of the classes of the
`r = |s|` chosen marks (each of square zero) and an additive intersection pairing `φ`, positivity
of `φ(L^{r-1} m)` gives one chosen mark `j` that `m` can replace: `φ((∏_{i ≠ j} x i) m) > 0`. -/
theorem sec9_mark_enters_product {R ι : Type*} [CommSemiring R] [DecidableEq ι] (φ : R →+ ℝ)
    (s : Finset ι)
    (hs : s.Nonempty) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) (m : R)
    (hpos : 0 < φ ((∑ i ∈ s, x i) ^ (s.card - 1) * m)) :
    ∃ j ∈ s, 0 < φ ((∏ i ∈ s.erase j, x i) * m) := by
  exact sec9_mark_enters_product_proved φ s hs x hx m hpos

/-! ## §10 Proof of Theorem A -/

/-- §10, "From density to dependence": "Of any `r+1` critical points either one is already
preperiodic, or two belong to the same one of the `r` classes represented by the basis." Here the
pair relation `R` ("on a preperiodic correspondence") is symmetric and transitive among wandering
marks, and every wandering mark is related to one of the `r` basis marks. -/
theorem sec10_two_in_one_class {ι : Type*} (wandering : ι → Prop) (R : ι → ι → Prop)
    (hsymm : ∀ a b, wandering a → wandering b → R a b → R b a)
    (htrans : ∀ a b c, wandering a → wandering b → wandering c → R a b → R b c → R a c)
    (r : ℕ) (c : Fin r → ι) (hc : ∀ i, wandering (c i))
    (hbasis : ∀ b, wandering b → ∃ i, R (c i) b) (p : Fin (r + 1) → ι) :
    (∃ i, ¬ wandering (p i)) ∨ ∃ i j, i ≠ j ∧ R (p i) (p j) := by
  exact sec10_two_in_one_class_proved wandering R hsymm htrans r c hc hbasis p

/-- §10, "From dependence to density": choice of periodic points `p_i` (one per coordinate, from
infinite sets of periodic points of the coordinate maps) "such that the full product of their
forward orbits avoids `E_{s₀}`", where `E` lies in the zero set of a nonzero polynomial `Q`
(the product of one nonzero `w`-coefficient of each `P_b`). Stated in an affine chart of each
factor: at most one periodic cycle of each factor meets the point at infinity (which may also be
wandering), so the sets `P i` omit every candidate on such a cycle; a cycle avoiding infinity never
meets an affine pole, so the values of `g i` at affine poles (extended arbitrarily) do not matter. -/
theorem sec10_whole_fiber_avoidance {K : Type*} [Field K] {r : ℕ} (g : Fin r → K → K)
    (P : Fin r → Set K) (hP : ∀ i, (P i).Infinite)
    (hper : ∀ i, ∀ p ∈ P i, ∃ n, 0 < n ∧ (g i)^[n] p = p)
    (Q : MvPolynomial (Fin r) K) (hQ : Q ≠ 0) :
    ∃ p : Fin r → K, (∀ i, p i ∈ P i) ∧
      ∀ n : Fin r → ℕ, MvPolynomial.eval (fun i => (g i)^[n i] (p i)) Q ≠ 0 := by
  exact sec10_whole_fiber_avoidance_proved g P hP hper Q hQ

/-- §10, "For every subsequent step, the extra orbit of `b` is restricted by `P_b` to a finite
fiber above one of finitely many tuples, since the tuple avoids `E_s`. Each extra orbit is
therefore finite." Abstractly: if the base tuples `z n` take finitely many values and every
`g^[n] w` lies in the finite fiber `fib (z n)`, then `w` is preperiodic for `g`. -/
theorem sec10_extra_orbit_finite {Z W : Type*} (z : ℕ → Z) (hz : (Set.range z).Finite)
    (fib : Z → Set W) (hfib : ∀ n, (fib (z n)).Finite) (g : W → W) (w : W)
    (hw : ∀ n, g^[n] w ∈ fib (z n)) :
    IsPreperiodic g w := by
  exact sec10_extra_orbit_finite_proved z hz fib hfib g w hw

/-- §10, "From dependence to density": "They are contractions into this polydisk for large `n`.
At a fixed point `z_n`, the chosen critical points at `s = s_n(z_n)` land on the continued cycles
after `n` steps. For every subsequent step, the extra orbit of `b` is restricted by `P_b` to a finite
fiber above one of finitely many tuples … Each extra orbit is therefore finite." Abstractly: `Z` is
the closed polydisk, `branch z` the parameter of the inverse branch at `z` (in the prescribed set
`U`), `cont s` the continued tuple of periodic points; if `z ↦ cont (branch z)` is a contraction,
`f^N` carries the chosen marks at `branch z` to the coordinates of `z`, the continued points are
periodic, and the extra marks' orbits lie in fibers `R` that are finite over tuples on the cycles,
then some parameter in `U` has every chosen and every extra mark with finite forward orbit. -/
theorem sec10_landing {ι J X S Z : Type*} [Fintype ι]
    [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
    (U : Set S) (f : S → X → X) (a : S → ι → X) (b : S → J → X)
    (R : S → J → (ι → X) → Set X) (N : ℕ)
    (branch : Z → S) (coord : Z → ι → X) (cont : S → Z) {k : ℝ≥0}
    (hcontract : ContractingWith k (cont ∘ branch))
    (hu : ∀ z, branch z ∈ U)
    (hinv : ∀ z i, (f (branch z))^[N] (a (branch z) i) = coord z i)
    (hper : ∀ s ∈ U, ∀ i, coord (cont s) i ∈ Function.periodicPts (f s))
    (havoid : ∀ s ∈ U, ∀ x : ι → X,
      (∀ i, x i ∈ Function.periodicOrbit (f s) (coord (cont s) i)) → ∀ j, (R s j x).Finite)
    (hrel : ∀ s ∈ U, ∀ j n, (f s)^[n] (b s j) ∈ R s j (fun i => (f s)^[n] (a s i))) :
    ∃ s ∈ U, (∀ i, (Set.range fun n : ℕ => (f s)^[n] (a s i)).Finite) ∧
      ∀ j, (Set.range fun n : ℕ => (f s)^[n] (b s j)).Finite := by
  exact sec10_landing_proved U f a b R N branch coord cont hcontract hu hinv hper havoid hrel

end BakerDeMarcoDAO
