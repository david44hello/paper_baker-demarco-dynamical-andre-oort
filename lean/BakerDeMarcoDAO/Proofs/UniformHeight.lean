-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Proofs.FamilyBounds
public import BakerDeMarcoDAO.Proofs.UniversalSylvester
public import BakerDeMarcoDAO.Proofs.Heights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Uniform height comparison for a varying binary lift

On an affine chart take polynomials in the parameters as coefficients
of a degree d lift. The adjugate is formed over that same coefficient
ring, before specialization. The nonvanishing resultant disappears by
scale invariance of the height. This gives an error bound uniform both
in iteration time and in the parameter away from the resultant locus.
-/

public section
namespace BakerDeMarcoDAO

open Height Height.AdmissibleAbsValues Filter Topology
variable {K I : Type*} [Field K] [AdmissibleAbsValues K] [Fintype I]

private theorem family_step {d m : ℕ}
    (p : Fin 2 → MvPolynomial (Fin 2) (MvPolynomial I K))
    (q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) (MvPolynomial I K))
    (hp : ∀ j, (p j).IsHomogeneous d) (hq : ∀ a, (q a).IsHomogeneous m)
    (r : MvPolynomial I K)
    (hcert : ∀ i, ∑ j, q (i,j) * p j = MvPolynomial.C r * MvPolynomial.X i ^ (m + d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : I → K), MvPolynomial.eval s r ≠ 0 → ∀ (x : Fin 2 → K),
      |logHeight (fun j => MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval s) (p j))) -
       d * logHeight x| ≤ C * (1 + chartHeight s) := by
  obtain ⟨U, hu⟩ := parametric_eval_bound p hp
  obtain ⟨L, hl⟩ := parametric_eval_bound q hq
  let T := (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2))
  let C := |U| + |L| + |T|
  refine ⟨C, by unfold C; positivity, fun s hr x => ?_⟩
  let e : MvPolynomial (Fin 2) (MvPolynomial I K) →+* K :=
    (MvPolynomial.eval x).comp (MvPolynomial.map (MvPolynomial.eval s))
  let y := fun j => e (p j)
  let A := fun a => e (q a)
  have he : (fun i => ∑ j, A (i,j) * y j) = MvPolynomial.eval s r • (x ^ (m + d)) := by
    funext i
    have hi := congrArg e (hcert i)
    rw [map_sum, map_mul, map_pow] at hi
    simp only [map_mul] at hi
    change _ = MvPolynomial.eval s r * x i ^ (m + d)
    simpa only [A, y, e, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C,
      MvPolynomial.map_X, MvPolynomial.eval_X] using hi
  have hlow := logHeight_linearMap_apply_le A y
  rw [he, logHeight_smul_eq_logHeight _ hr, logHeight_pow, Nat.cast_add] at hlow
  change ((m : ℝ) + d) * logHeight x ≤ T + logHeight A + logHeight y at hlow
  have hco : logHeight A ≤ L * (1 + chartHeight s) + m * logHeight x := hl s x
  have hhi : logHeight y ≤ U * (1 + chartHeight s) + d * logHeight x := hu s x
  have hbase : 1 ≤ 1 + chartHeight s := le_add_of_nonneg_right (chartHeight_nonneg s)
  have hbase' : 0 ≤ 1 + chartHeight s := zero_le_one.trans hbase
  have hT : T ≤ |T| * (1 + chartHeight s) :=
    (le_abs_self T).trans (le_mul_of_one_le_right (abs_nonneg T) hbase)
  have hL := mul_le_mul_of_nonneg_right (le_abs_self L) hbase'
  have hU := mul_le_mul_of_nonneg_right (le_abs_self U) hbase'
  change |logHeight y - (d : ℝ) * logHeight x| ≤ C * (1 + chartHeight s)
  unfold C
  rw [add_mul, add_mul]
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg (abs_nonneg U) hbase']
  · linarith [mul_nonneg (abs_nonneg L) hbase', mul_nonneg (abs_nonneg T) hbase']

/-- Uniform comparison on the nonvanishing locus of the resultant of
a polynomial family, with one constant for all parameters, initial
vectors and times. Heights use one fixed admissible set of places. -/
theorem sec8_uniform_height_proved (P Q : Polynomial (MvPolynomial I K)) (d : ℕ)
    (hd : 2 ≤ d) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : I → K, MvPolynomial.eval s (P.resultant Q d d) ≠ 0 →
      let F := fun (x : Fin 2 → K) (i : Fin 2) => MvPolynomial.eval x
        (MvPolynomial.map (MvPolynomial.eval s) (![P.homogenize d, Q.homogenize d] i))
      ∃ H : (Fin 2 → K) → ℝ, (∀ x, Tendsto (fun n : ℕ =>
          logHeight (F^[n] x) / (d : ℝ) ^ n) atTop (𝓝 (H x))) ∧
        (∀ x, H (F x) = (d : ℝ) * H x) ∧
        ∀ x n, |logHeight (F^[n] x) - (d : ℝ) ^ n * H x| ≤
          C * (1 + logHeight (fun i : Option I => i.elim 1 s)) := by
  let p := ![P.homogenize d, Q.homogenize d]
  have hdeg : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hhom : ∀ i, (p i).IsHomogeneous d := by
    intro i
    fin_cases i <;> exact Polynomial.isHomogeneous_homogenize _
  obtain ⟨q, hq', hcert⟩ := Family.homogeneous_adjugate P Q d (by omega) hp hq
  obtain ⟨C, hc, hstep⟩ := family_step p q hhom hq' (P.resultant Q d d) hcert
  refine ⟨C / (d - 1 : ℝ), div_nonneg hc (sub_nonneg.mpr hdeg.le), fun s hs => ?_⟩
  let F := fun (x : Fin 2 → K) (i : Fin 2) => MvPolynomial.eval x
    (MvPolynomial.map (MvPolynomial.eval s) (p i))
  obtain ⟨H, hlim, hclose, heq⟩ :=
    sec8_canonical_height_proved F logHeight d _ hdeg (hstep s hs)
  refine ⟨H, hlim, heq, fun x n => ?_⟩
  have hi (k : ℕ) : H (F^[k] x) = (d : ℝ) ^ k * H x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', heq, ih, pow_succ', mul_assoc]
  change |logHeight (F^[n] x) - (d : ℝ) ^ n * H x| ≤ _
  rw [← hi, abs_sub_comm, div_mul_eq_mul_div]
  exact hclose _

end BakerDeMarcoDAO
