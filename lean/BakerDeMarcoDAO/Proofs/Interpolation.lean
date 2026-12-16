-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Pi

public section
namespace BakerDeMarcoDAO

open Module MvPolynomial

/-- Count the exponent choices separately in the two coordinates. -/
theorem bidegree_dimension (K : Type*) [Field K] (l : ℕ) :
    finrank K (restrictDegree (Fin 2) K l) = (l + 1) ^ 2 := by
  let exps := {a : Fin 2 →₀ ℕ | ∀ i, a i ≤ l}
  let e : exps ≃ (Fin 2 → Fin (l+1)) :=
    { toFun := fun a i => ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
      invFun := fun b => ⟨Finsupp.equivFunOnFinite.symm (fun i => (b i).val),
        fun i => by simpa using Nat.le_of_lt_succ (b i).isLt⟩
      left_inv := by intro a; ext i; simp
      right_inv := by intro b; ext i; simp }
  let B := (basisRestrictSupport K exps).reindex e
  exact (Module.finrank_eq_card_basis B).trans (by simp)

theorem sec7_interpolation_proved {K : Type*} [Field K] (l : ℕ) (pts : Finset (Fin 2 → K))
    (hcard : pts.card < (l + 1) ^ 2) :
    ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F ∈ MvPolynomial.restrictDegree (Fin 2) K l ∧
      ∀ z ∈ pts, MvPolynomial.eval z F = 0 := by
  let V := restrictDegree (Fin 2) K l
  let ev : V →ₗ[K] (pts → K) :=
    LinearMap.pi fun z => ((aeval z.val).toLinearMap.comp V.subtype)
  have hd : finrank K (pts → K) < finrank K V := by
    rw [show finrank K V = _ from bidegree_dimension K l, Module.finrank_pi]
    simpa using hcard
  obtain ⟨F, hF, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hd)
  refine ⟨F.val, fun h => hn (Subtype.ext h), F.property, fun z hz => ?_⟩
  have he := congrFun (LinearMap.mem_ker.mp hF) ⟨z, hz⟩
  change aeval z F.val = 0 at he
  simpa only [aeval_eq_eval] using he

end BakerDeMarcoDAO
