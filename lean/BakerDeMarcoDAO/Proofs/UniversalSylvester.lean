-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FinCases

/-!
# Both pure powers from one Sylvester adjugate

Work over the coefficient ring before specializing the parameter.
Allow degree drops in either affine polynomial. The determinant is
computed using the common homogeneous degree throughout.
-/

public section
namespace BakerDeMarcoDAO.Family
open Polynomial

variable {K : Type*} [CommRing K]

private theorem affine_adjugate (P Q : K[X]) (d : ℕ)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (T : K[X]) (ht : T.degree < ↑(d + d)) :
    ∃ A B : K[X], A.natDegree ≤ d - 1 ∧ B.natDegree ≤ d - 1 ∧
      A * P + B * Q = C (P.resultant Q d d) * T := by
  let t : degreeLT K (d + d) := ⟨T, mem_degreeLT.mpr ht⟩
  let u : degreeLT K d × degreeLT K d := adjSylvester P Q t
  have hdeg (v : degreeLT K d) : v.val.natDegree ≤ d - 1 := by
    by_cases hz : v.val = 0
    · simp [hz]
    have := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp v.property)
    omega
  have he : ((sylvesterMap P Q hp hq u)).val = _ :=
    congrArg (fun v : degreeLT K (d + d) => v.val)
      (LinearMap.congr_fun (sylvesterMap_comp_adjSylvester P Q hp hq) t)
  refine ⟨u.2.val, u.1.val, hdeg _, hdeg _, ?_⟩
  change P * u.2.val + Q * u.1.val = (P.resultant Q d d) • T at he
  rw [mul_comm _ P, mul_comm _ Q, he, smul_eq_C_mul]

variable [Nontrivial K]

/-- The coefficients have degree d-1, and both identities contain the
same resultant. -/
theorem homogeneous_adjugate (P Q : K[X]) (d : ℕ)
    (hd : 0 < d) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K,
      (∀ a, (q a).IsHomogeneous (d - 1)) ∧
      ∀ i : Fin 2, ∑ j : Fin 2, q (i,j) * ![P.homogenize d, Q.homogenize d] j =
        MvPolynomial.C (P.resultant Q d d) * MvPolynomial.X i ^ (d - 1 + d) := by
  let T (i : Fin 2) : K[X] := if i = 0 then X ^ (d-1+d) else 1
  have ht (i : Fin 2) : (T i).degree < ↑(d + d) := by
    have hlt : d-1+d < d+d := by omega
    have hpos : 0 < d+d := by omega
    fin_cases i
    · change degree (X ^ (d-1+d) : K[X]) < _
      rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hlt
    · change degree (1 : K[X]) < _
      rw [degree_one]
      exact WithBot.coe_lt_coe.mpr hpos
  have hhom (i : Fin 2) :
      (T i).homogenize (d-1+d) = MvPolynomial.X i ^ (d-1+d) := by
    fin_cases i <;> simp [T]
  choose A B hA hB he using fun i => affine_adjugate P Q d hp hq (T i) (ht i)
  refine ⟨fun a => ![(A a.1).homogenize (d-1), (B a.1).homogenize (d-1)] a.2, ?_, ?_⟩
  · rintro ⟨i, j⟩
    fin_cases j <;> exact isHomogeneous_homogenize _
  · intro i
    have h := congrArg (fun F : K[X] => F.homogenize (d - 1 + d)) (he i)
    rw [homogenize_add, homogenize_mul _ _ (hA i) hp, homogenize_mul _ _ (hB i) hq,
        homogenize_C_mul, hhom] at h
    rw [Fin.sum_univ_two]
    exact h

end BakerDeMarcoDAO.Family
