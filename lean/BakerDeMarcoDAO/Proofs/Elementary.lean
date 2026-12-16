-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary steps of §3, §4 and §7

Proofs of the paper's elementary arithmetic and real-analytic claims:

* `sec3_degree_recurrence_proved`: the degree recurrence `D_{n+1} ≤ d D_n + C` gives
  `D_n ≤ d^n (D_0 + C)`, via the invariant `D_n + C ≤ d^n (D_0 + C)` (uses `d ≥ 2`).
* `sec3_riemann_hurwitz_twice_proved`: eliminating `χ` between two Riemann–Hurwitz formulas.
* `sec4_scales_crossed_proved`: once `C 2^{-k} < b`, the first index `j` with `x s j` below the dyadic
  scale `C 2^{-k}` has `x s j ≥ a₀ x s (j-1) ≥ a₀ C 2^{-k} > c 2^{-k}`.
* `sec7_intersection_bound_fails_proved`: `l (1 + α⁻¹)` grows linearly while
  `β ((l+1)^2 - 1) = β l (l + 2)` grows quadratically.
-/

@[expose] public section

namespace BakerDeMarcoDAO

open Filter Topology

/-! ## §3 -/

/-- The invariant behind the degree recurrence: `D n + C ≤ d^n (D 0 + C)`. The step uses
`2 C ≤ d C`, i.e. `d ≥ 2`. -/
theorem degree_recurrence_invariant (d C : ℕ) (hd : 2 ≤ d) (D : ℕ → ℕ)
    (hrec : ∀ n, D (n + 1) ≤ d * D n + C) (n : ℕ) :
    D n + C ≤ d ^ n * (D 0 + C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2C : 2 * C ≤ d * C := Nat.mul_le_mul_right C hd
    calc D (n + 1) + C ≤ d * D n + 2 * C := by have := hrec n; omega
      _ ≤ d * (D n + C) := by rw [Nat.mul_add]; omega
      _ ≤ d * (d ^ n * (D 0 + C)) := Nat.mul_le_mul_left d ih
      _ = d ^ (n + 1) * (D 0 + C) := by ring

theorem sec3_degree_recurrence_proved (d C : ℕ) (hd : 2 ≤ d) (D : ℕ → ℕ)
    (hrec : ∀ n, D (n + 1) ≤ d * D n + C) (n : ℕ) :
    D n ≤ d ^ n * (D 0 + C) :=
  (Nat.le_add_right _ _).trans (degree_recurrence_invariant d C hd D hrec n)

theorem sec3_riemann_hurwitz_twice_proved (χ p Bp q B : ℤ)
    (hpencil : χ = 2 * p - Bp) (horig : χ = 2 * q - B) :
    B = Bp - 2 * p + 2 * q := by
  omega

/-! ## §4 -/

theorem sec4_scales_crossed_proved {ι : Type*} (x : ι → ℕ → ℝ) (a₀ b c C : ℝ) (hb : 0 < b)
    (hx0 : ∀ s, b ≤ x s 0) (hlim : ∀ s, Tendsto (x s) atTop (𝓝 0)) (ha₀ : 0 < a₀)
    (hratio : ∀ s j, a₀ * x s j ≤ x s (j + 1)) (hc : 0 < c) (hcC : c < a₀ * C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s, ∃ j, c * (2 : ℝ)⁻¹ ^ k < x s j ∧ x s j < C * (2 : ℝ)⁻¹ ^ k := by
  classical
  have hC : 0 < C := pos_of_mul_pos_right (hc.trans hcC) ha₀.le
  -- The dyadic scales `C 2^{-k}` tend to zero, so eventually they lie below the common bound `b`.
  have hscale : Tendsto (fun k : ℕ => C * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul C
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hscale.eventually (gt_mem_nhds hb))
  refine ⟨k₀, fun k hk s => ?_⟩
  have hε : 0 < C * (2 : ℝ)⁻¹ ^ k := by positivity
  -- Some term of the sequence lies below the scale; take the first one.
  have hex : ∃ j, x s j < C * (2 : ℝ)⁻¹ ^ k := ((hlim s).eventually (gt_mem_nhds hε)).exists
  have hfirst : Nat.find hex ≠ 0 := by
    intro h
    have h0 := Nat.find_spec hex
    rw [h] at h0
    linarith [hk₀ k hk, hx0 s]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hfirst
  have hbelow : x s (i + 1) < C * (2 : ℝ)⁻¹ ^ k := by
    have h1 := Nat.find_spec hex
    rwa [hi] at h1
  have habove : C * (2 : ℝ)⁻¹ ^ k ≤ x s i := not_lt.1 (Nat.find_min hex (by omega))
  refine ⟨i + 1, ?_, hbelow⟩
  calc c * (2 : ℝ)⁻¹ ^ k < a₀ * C * (2 : ℝ)⁻¹ ^ k :=
        mul_lt_mul_of_pos_right hcC (by positivity)
    _ = a₀ * (C * (2 : ℝ)⁻¹ ^ k) := by ring
    _ ≤ a₀ * x s i := mul_le_mul_of_nonneg_left habove ha₀.le
    _ ≤ x s (i + 1) := hratio s i

/-! ## §7 -/

theorem sec7_intersection_bound_fails_proved (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, (l : ℝ) * (1 + α⁻¹) < β * (((l : ℝ) + 1) ^ 2 - 1) := by
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt ((1 + α⁻¹) / β)
  refine ⟨l₀, fun l hl => ?_⟩
  have hl' : (1 + α⁻¹) / β < l := lt_of_lt_of_le hl₀ (by exact_mod_cast hl)
  have hl0 : (0 : ℝ) < l := lt_trans (by positivity) hl'
  have hlin : 1 + α⁻¹ < β * l := by
    rw [div_lt_iff₀ hβ] at hl'
    linarith
  -- `β ((l+1)^2 - 1) = l (β l) + 2 β l` and `l (1 + α⁻¹) < l (β l)`.
  have key := mul_lt_mul_of_pos_left hlin hl0
  nlinarith [mul_pos hβ hl0]

end BakerDeMarcoDAO
