-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Proofs.Avoidance
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Avoiding whole polynomial fibers on products of projective lines

Use the affine chart with one extra point `none` at infinity. For a finite
family of nonzero equations in a last variable, one nonzero coefficient from
each suffices. Select cycles on which their product stays nonzero, also
avoiding infinity in every base coordinate. The last variable may still
take the value infinity.
-/

public section
namespace OrbitSelection
open Function Set
variable {K ι J : Type*} [Field K] [DecidableEq ι]

/-- On a line through a nonzero value of a polynomial, only finitely many
values of the varying coordinate can be zeros. -/
theorem finite_line_zeros (P : MvPolynomial ι K) (x : ι → K)
    (hx : MvPolynomial.eval x P ≠ 0) (i : ι) :
    {t | MvPolynomial.eval (update x i t) P = 0}.Finite := by
  let g := update (Polynomial.C ∘ x) i Polynomial.X
  let q := MvPolynomial.eval₂ Polynomial.C g P
  have h (t : K) : q.eval t = MvPolynomial.eval (update x i t) P := by
    have hf : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext c
      simp
    have hg : (fun j => Polynomial.eval t (g j)) = update x i t := by
      funext j
      by_cases e : j = i <;> simp [g, e]
    unfold q
    rw [MvPolynomial.polynomial_eval_eval₂, hf, hg, MvPolynomial.eval₂_id]
  have hq : q ≠ 0 := by
    intro hq
    apply hx
    simpa [hq] using (h (x i)).symm
  exact (Polynomial.finite_setOfPred_isRoot hq).subset fun t ht => (h t).trans ht

variable [Infinite K] [Fintype ι]

/-- Entire periodic orbits can be kept in the affine chart and disjoint
from a given proper polynomial zero locus, at independent iterate times. -/
theorem affine_product_avoiding (f : ι → Option K → Option K) (D : ι → Set (Option K))
    (hD : ∀ i, (D i).Infinite) (hp : ∀ i, D i ⊆ periodicPts (f i))
    (P : MvPolynomial ι K) (hP : P ≠ 0) :
    ∃ p : ι → Option K, (∀ i, p i ∈ D i) ∧
      ∀ y : ι → Option K, (∀ i, y i ∈ periodicOrbit (f i) (p i)) →
        ∃ x : ι → K, y = some ∘ x ∧ MvPolynomial.eval x P ≠ 0 := by
  let good (y : ι → Option K) := ∃ x : ι → K, y = some ∘ x ∧ MvPolynomial.eval x P ≠ 0
  have hex : ∃ x : ι → K, MvPolynomial.eval x P ≠ 0 := by
    by_contra! he
    exact hP (MvPolynomial.funext fun x => by simp [he x])
  obtain ⟨a, ha⟩ := hex
  have hline : ∀ y ∉ {z | good z}ᶜ, ∀ i, {w | update y i w ∈ {z | good z}ᶜ}.Finite := by
    intro y hy i
    obtain ⟨x, rfl, hx⟩ := (not_not.mp hy : good y)
    apply ((finite_line_zeros P x hx i).image (some : K → Option K) |>.insert none).subset
    intro w hw
    cases w with
    | none => exact Or.inl rfl
    | some t =>
      refine Or.inr ⟨t, ?_, rfl⟩
      by_contra h
      exact hw ⟨update x i t, (comp_update some x i t).symm, h⟩
  obtain ⟨p, h, hs⟩ := product_avoiding f D {z | good z}ᶜ hD hp
    ⟨_, not_not.mpr (show good (some ∘ a) from ⟨a, rfl, ha⟩)⟩ hline
  exact ⟨p, h, fun y hy => not_not.mp (hs y hy)⟩

/-- Simultaneous whole-fiber avoidance for all extra marks. The polynomial
in the last variable stays nonzero throughout the entire product of cycles,
so even allowing the point at infinity leaves a finite last fiber. -/
theorem polynomial_fibers [Fintype J]
    (f : ι → Option K → Option K) (D : ι → Set (Option K))
    (hD : ∀ i, (D i).Infinite) (hp : ∀ i, D i ⊆ periodicPts (f i))
    (P : J → Polynomial (MvPolynomial ι K)) (hP : ∀ j, P j ≠ 0) :
    ∃ p : ι → Option K, (∀ i, p i ∈ D i) ∧
      ∀ y : ι → Option K, (∀ i, y i ∈ periodicOrbit (f i) (p i)) →
        ∃ x : ι → K, y = some ∘ x ∧ ∀ j,
          let q := (P j).map (MvPolynomial.eval x)
          q ≠ 0 ∧ (insert none (some '' {w | q.eval w = 0})).Finite := by
  let coeff (j : J) := (P j).leadingCoeff
  have hc (j : J) : coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hP j)
  obtain ⟨p, h, hs⟩ := affine_product_avoiding f D hD hp (∏ j, coeff j)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hc j)
  refine ⟨p, h, fun y hy => ?_⟩
  obtain ⟨x, hx, hn⟩ := hs y hy
  rw [map_prod] at hn
  refine ⟨x, hx, fun j => ?_⟩
  have hq : (P j).map (MvPolynomial.eval x) ≠ 0 := by
    intro hq
    have hz := congrArg (fun q : Polynomial K => q.coeff (P j).natDegree) hq
    apply Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)
    change ((P j).map (MvPolynomial.eval x)).coeff (P j).natDegree =
      (0 : Polynomial K).coeff (P j).natDegree at hz
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hz
    exact hz
  exact ⟨hq, ((Polynomial.finite_setOfPred_isRoot hq).image some).insert none⟩

end OrbitSelection
