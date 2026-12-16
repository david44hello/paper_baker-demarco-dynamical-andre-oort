-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Defs.Core
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Canonical heights via the geometric estimate

Bound successive increments of the normalized height along a single
orbit. The series of bounds has sum `C / (d - 1)`, independent of the
point. The finiteness assumption is needed only on the invariant set.
-/

public section
namespace BakerDeMarcoDAO
open Filter Topology Function

theorem sec8_canonical_height_proved {X : Type*} (f : X → X) (h : X → ℝ) (d C : ℝ) (hd : 1 < d)
    (hC : ∀ x, |h (f x) - d * h x| ≤ C) :
    ∃ hhat : X → ℝ, (∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / d ^ n) atTop (𝓝 (hhat x))) ∧
      (∀ x, |hhat x - h x| ≤ C / (d - 1)) ∧ (∀ x, hhat (f x) = d * hhat x) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hr : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  let u (x : X) (n : ℕ) := h (f^[n] x) / d ^ n
  have hstep (x : X) (n : ℕ) :
      dist (u x n) (u x (n + 1)) ≤ (C / d) * (d⁻¹) ^ n := by
    rw [dist_comm, Real.dist_eq]
    unfold u
    rw [iterate_succ_apply']
    have hdiff : h (f (f^[n] x)) / d ^ (n+1) - h (f^[n] x) / d ^ n =
        (h (f (f^[n] x)) - d * h (f^[n] x)) / d ^ (n+1) := by
      rw [pow_succ]
      field_simp
    rw [hdiff, abs_div, abs_of_pos (pow_pos hd0 _)]
    calc
      _ ≤ C / d ^ (n + 1) := div_le_div_of_nonneg_right (hC _) (pow_pos hd0 _).le
      _ = _ := by rw [pow_succ, inv_pow]; field_simp
  choose H hlim using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hr (hstep x))
  refine ⟨H, hlim, fun x => ?_, fun x => ?_⟩
  · have hb := dist_le_of_le_geometric_of_tendsto₀ _ _ hr (hstep x) (hlim x)
    have hden : 0 < d - 1 := sub_pos.mpr hd
    have he : C / d / (1 - d⁻¹) = C / (d - 1) := by
      rw [show 1 - d⁻¹ = (d - 1)/d by field_simp]
      field_simp
    rw [dist_comm, Real.dist_eq, he] at hb
    simpa [u] using hb
  · apply tendsto_nhds_unique (hlim (f x))
    have ht := ((hlim x).comp (tendsto_add_atTop_nat 1)).const_mul d
    apply ht.congr'
    filter_upwards with n
    simp only [comp_apply, u, iterate_succ_apply, pow_succ]
    field_simp

theorem sec9_zero_height_iff_preperiodic_proved {X : Type*} (f : X → X) (h hhat : X → ℝ) (d C : ℝ)
    (hd : 1 < d) (hC : ∀ y, |h (f y) - d * h y| ≤ C)
    (hlim : ∀ y, Tendsto (fun n : ℕ => h (f^[n] y) / d ^ n) atTop (𝓝 (hhat y)))
    (S : Set X) (hS : ∀ y ∈ S, f y ∈ S) (hN : ∀ B : ℝ, {y | y ∈ S ∧ h y ≤ B}.Finite)
    (x : X) (hx : x ∈ S) :
    hhat x = 0 ↔ IsPreperiodic f x := by
  obtain ⟨H, hH, hbound, hfun⟩ := sec8_canonical_height_proved f h d C hd hC
  have heq : hhat = H := funext fun y => tendsto_nhds_unique (hlim y) (hH y)
  subst hhat
  have hiter (n : ℕ) : H (f^[n] x) = d ^ n * H x := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hfun, ih, pow_succ']; exact (mul_assoc ..).symm
  constructor
  · intro hz
    have hmem (n : ℕ) : f^[n] x ∈ S := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [iterate_succ_apply']; exact hS _ ih
    have hf : (Set.range fun n : ℕ => f^[n] x).Finite := by
      apply (hN (C / (d - 1))).subset
      rintro _ ⟨n, rfl⟩
      refine ⟨hmem n, ?_⟩
      have hb := hbound (f^[n] x)
      rw [hiter, hz, mul_zero, zero_sub, abs_neg] at hb
      exact (le_abs_self _).trans hb
    by_contra hn
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => f^[n] x) ?_) hf
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact (hn ⟨m, n, hlt, hmn⟩).elim
    · rfl
    · exact (hn ⟨n, m, hgt, hmn.symm⟩).elim
  · rintro ⟨m, n, hlt, hmn⟩
    have he := congrArg H hmn
    rw [hiter, hiter] at he
    by_contra hn
    exact (pow_lt_pow_right₀ hd hlt).ne (mul_right_cancel₀ hn he)

end BakerDeMarcoDAO
