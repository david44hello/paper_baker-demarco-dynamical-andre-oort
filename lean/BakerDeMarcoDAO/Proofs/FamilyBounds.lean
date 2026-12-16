-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Uniform height bounds for polynomial families on an affine chart

Separate the parameter coefficients from the monomials in the fiber.
Only the latter contribute to the degree multiplying the fiber height.
-/

@[expose] public section
namespace BakerDeMarcoDAO
open Height Height.AdmissibleAbsValues MvPolynomial
variable {K I J : Type*} [Field K] [AdmissibleAbsValues K]

private theorem logHeight_prod_le [Fintype J] {A : Type*} (t : Finset A)
    (u : A → J → K) :
    logHeight (∏ i ∈ t, u i) ≤ ∑ i ∈ t, logHeight (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (logHeight_mul_le _ _).trans (add_le_add_right ih _)

private theorem tuple_height_le [Fintype J] (x : J → K) :
    logHeight x ≤ ∑ j, logHeight₁ (x j) := by
  classical
  let u (j i : J) := if i = j then x j else 1
  have he : ∏ j, u j = x := by
    funext i
    rw [Finset.prod_apply]
    simp [u]
  refine (congrArg logHeight he).symm.le.trans ((logHeight_prod_le Finset.univ u).trans ?_)
  apply Finset.sum_le_sum
  intro j _
  let pick (i : J) : Fin 2 := if i = j then 0 else 1
  have hu : u j = ![x j, 1] ∘ pick := by
    funext i
    by_cases h : i = j <;> simp [u, pick, h]
  rw [hu, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

variable [Fintype I]

/-- Height in the affine chart, computed after adjoining a unit coordinate. -/
noncomputable def chartHeight (s : I → K) : ℝ := logHeight (fun i : Option I => i.elim 1 s)

theorem chartHeight_nonneg (s : I → K) : 0 ≤ chartHeight s := logHeight_nonneg _

private theorem coord_height_le (s : I → K) (i : I) : logHeight₁ (s i) ≤ chartHeight s := by
  let p : Option I → K := fun j => j.elim 1 s
  have he : ![s i, 1] = p ∘ ![some i, none] := by funext j; fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, he]
  exact logHeight_comp_le _ _

private theorem affine_scalar_bound (P : MvPolynomial I K) :
    ∃ C : ℝ, ∀ s : I → K, logHeight₁ (eval s P) ≤ C * (1 + chartHeight s) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨logHeight₁ c, fun s => ?_⟩
    rw [eval_C]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (chartHeight_nonneg s))
  | add p q ihp ihq =>
    obtain ⟨A, ha⟩ := ihp
    obtain ⟨B, hb⟩ := ihq
    let T := (totalWeight K : ℝ) * Real.log 2
    have ht : 0 ≤ T := by unfold T; positivity
    refine ⟨T + A + B, fun s => ?_⟩
    rw [map_add]
    apply (logHeight₁_add_le _ _).trans
    change T + _ + _ ≤ _
    linarith [ha s, hb s, mul_nonneg ht (chartHeight_nonneg s)]
  | mul_X p i ih =>
    obtain ⟨A, ha⟩ := ih
    refine ⟨A + 1, fun s => ?_⟩
    rw [map_mul, eval_X]
    apply (logHeight₁_mul_le _ _).trans
    linarith [ha s, coord_height_le s i]

theorem affine_tuple_bound [Fintype J] (p : J → MvPolynomial I K) :
    ∃ C : ℝ, ∀ s : I → K, logHeight (fun j => eval s (p j)) ≤ C * (1 + chartHeight s) := by
  choose A hA using fun j => affine_scalar_bound (p j)
  refine ⟨∑ j, A j, fun s => (tuple_height_le _).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hA j s

/-- A family of degree m forms in the fiber variables whose coefficients
are polynomial in the parameter has an error O(1 + h(s)). -/
theorem parametric_eval_bound [Fintype J] {m : ℕ}
    (p : J → MvPolynomial (Fin 2) (MvPolynomial I K)) (hp : ∀ j, (p j).IsHomogeneous m) :
    ∃ C : ℝ, ∀ (s : I → K) (x : Fin 2 → K),
      logHeight (fun j => eval x (MvPolynomial.map (eval s) (p j))) ≤
        C * (1 + chartHeight s) + m * logHeight x := by
  classical
  let T := Finset.univ.biUnion fun j => (p j).support
  let mon : T → MvPolynomial (Fin 2) K := fun a => monomial a.val 1
  have hm (a : T) : (mon a).IsHomogeneous m := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp a.property
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hp j (mem_support_iff.mp hj)
  let coeffs : J × T → MvPolynomial I K := fun z => (p z.1).coeff z.2.val
  obtain ⟨A, ha⟩ := affine_tuple_bound coeffs
  obtain ⟨B, hb⟩ := logHeight_eval_le' hm
  let D := (totalWeight K : ℝ) * Real.log (Nat.card T)
  refine ⟨A + |D + B|, fun s x => ?_⟩
  let mat := fun z => eval s (coeffs z)
  let vals := fun a => eval x (mon a)
  have he (j : J) : eval x (MvPolynomial.map (eval s) (p j)) =
      ∑ a : T, mat (j,a) * vals a := by
    rw [eval_map, eval₂_eq]
    let term (a : Fin 2 →₀ ℕ) :=
      eval s ((p j).coeff a) * a.prod (fun i e => x i ^ e)
    calc
      _ = ∑ a ∈ T, term a := by
        apply Finset.sum_subset (fun a ha => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩)
        intro a _ hn
        simp [notMem_support_iff.mp hn]
      _ = _ := by
        rw [← Finset.sum_attach]
        apply Finset.sum_congr rfl
        intro a _
        simp [term, mat, coeffs, vals, mon, eval_monomial]
  simp_rw [he]
  refine (logHeight_linearMap_apply_le mat vals).trans ?_
  change D + logHeight mat + logHeight vals ≤ _
  have h₁ : logHeight mat ≤ A * (1 + chartHeight s) := ha s
  have h₂ : logHeight vals ≤ B + m * logHeight x := hb x
  linarith [le_abs_self (D+B), mul_nonneg (abs_nonneg (D+B)) (chartHeight_nonneg s)]

end BakerDeMarcoDAO
