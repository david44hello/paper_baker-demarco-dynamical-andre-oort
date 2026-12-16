-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Proofs of the measure-theoretic and real-analytic claims (§7, §9)

* `sec7_charged_curve_preperiodic_proved`: a set whose iterates all carry mass at least `m ≠ 0`,
  with distinct iterates almost disjoint, must be preperiodic in a finite measure space.
* `sec9_concavity_exchange_proved`: the concavity inequality together with the expansion of `B^r`
  forces `L^{r-1}·M > 0`.
-/

@[expose] public section

namespace BakerDeMarcoDAO

open MeasureTheory

/-! ## §7 -/

/-- If `C` is not preperiodic, then distinct indices give distinct iterates. -/
theorem iterates_pairwise_ne_of_not_preperiodic {β : Type*} (F : β → β) (C : β)
    (hnp : ¬ IsPreperiodic F C) : Pairwise fun i j => F^[i] C ≠ F^[j] C := by
  intro i j hij heq
  rcases lt_or_gt_of_ne hij with h | h
  · exact hnp ⟨i, j, h, heq⟩
  · exact hnp ⟨j, i, h, heq.symm⟩

theorem sec7_charged_curve_preperiodic_proved {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : Set α → Set α) (C : Set α) (m : ENNReal) (hm : m ≠ 0)
    (hmeas : ∀ n, MeasurableSet (F^[n] C)) (hmass : ∀ n, m ≤ μ (F^[n] C))
    (hdisj : ∀ i j, F^[i] C ≠ F^[j] C → μ (F^[i] C ∩ F^[j] C) = 0) :
    IsPreperiodic F C := by
  by_contra hnp
  have hne := iterates_pairwise_ne_of_not_preperiodic F C hnp
  -- The iterates are pairwise almost disjoint, so the measure of their union is the sum.
  have hunion : μ (⋃ n, F^[n] C) = ∑' n, μ (F^[n] C) :=
    measure_iUnion₀ (fun i j hij => hdisj i j (hne hij)) fun n => (hmeas n).nullMeasurableSet
  -- Each term is at least `m ≠ 0`, so the sum is infinite.
  have htop : ∑' n, μ (F^[n] C) = ⊤ :=
    top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hm).symm.le.trans
      (ENNReal.tsum_le_tsum hmass))
  exact measure_ne_top μ _ (hunion.trans htop)

/-! ## §9 -/

/-- Raising `a · B^{1/r} ≤ y` to the `r`-th power: `a^r · b ≤ y^r` for any `0 ≤ b ≤ B`. -/
theorem pow_bound_of_rpow_inv_bound (r : ℕ) (hr : r ≠ 0) {a B b y : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hbB : b ≤ B) (h : a * B ^ ((1 : ℝ) / r) ≤ y) : a ^ r * b ≤ y ^ r := by
  have hB : 0 ≤ B := hb.trans hbB
  have hpow := pow_le_pow_left₀ (by positivity) h r
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hB hr] at hpow
  exact (mul_le_mul_of_nonneg_left hbB (by positivity)).trans hpow

theorem sec9_concavity_exchange_proved (r : ℕ) (hr : 2 ≤ r) (Lr MA LM LA : ℝ) (Bpow : ℚ → ℝ)
    (hLr : 0 < Lr) (hMA : 0 < MA) (hLM : 0 ≤ LM)
    (hconc : ∀ ε : ℚ, 0 < ε →
      Lr ^ (((r : ℝ) - 1) / r) * Bpow ε ^ ((1 : ℝ) / r) ≤ LM + (ε : ℝ) * LA)
    (hexp : ∀ ε : ℚ, 0 < ε → (r : ℝ) * (ε : ℝ) ^ (r - 1) * MA ≤ Bpow ε) :
    0 < LM := by
  refine lt_of_le_of_ne hLM fun hLM0 => ?_
  subst hLM0
  have hr0 : r ≠ 0 := by omega
  set a : ℝ := Lr ^ (((r : ℝ) - 1) / r) with ha_def
  have ha : 0 < a := Real.rpow_pos_of_pos hLr _
  -- The positive constant `c = a^r · r · MA` and a positive bound `M ≥ LA^r`.
  set c : ℝ := a ^ r * (r * MA) with hc_def
  have hc : 0 < c := by positivity
  set M : ℝ := |LA| ^ r + 1 with hM_def
  have hM : 0 < M := by positivity
  have hLAM : LA ^ r ≤ M := by
    rw [hM_def, ← abs_pow]
    linarith [le_abs_self (LA ^ r)]
  -- Pick a small rational `q` with `q · M < c`.
  obtain ⟨q, hq0, hqc⟩ := exists_rat_btwn (div_pos hc hM)
  have hq : (0 : ℚ) < q := by exact_mod_cast hq0
  have hqM : (q : ℝ) * M < c := (lt_div_iff₀ hM).mp hqc
  -- Concavity at `ε = q` (with `LM = 0`), raised to the `r`-th power.
  have hb : 0 ≤ (r : ℝ) * (q : ℝ) ^ (r - 1) * MA := by positivity
  have hkey := pow_bound_of_rpow_inv_bound r hr0 ha.le hb (hexp q hq)
    (by simpa only [zero_add] using hconc q hq)
  -- `q^{r-1} · c ≤ q^{r-1} · (q · M)`, hence `c ≤ q · M`.
  have hpow : (0 : ℝ) < (q : ℝ) ^ (r - 1) := pow_pos hq0 _
  have hcle : (q : ℝ) ^ (r - 1) * c ≤ (q : ℝ) ^ (r - 1) * ((q : ℝ) * M) := by
    calc (q : ℝ) ^ (r - 1) * c = a ^ r * ((r : ℝ) * (q : ℝ) ^ (r - 1) * MA) := by
          rw [hc_def]; ring
      _ ≤ ((q : ℝ) * LA) ^ r := hkey
      _ = (q : ℝ) ^ (r - 1) * (q : ℝ) * LA ^ r := by rw [mul_pow, pow_sub_one_mul hr0]
      _ ≤ (q : ℝ) ^ (r - 1) * (q : ℝ) * M :=
          mul_le_mul_of_nonneg_left hLAM (by positivity)
      _ = (q : ℝ) ^ (r - 1) * ((q : ℝ) * M) := by ring
  exact absurd (le_of_mul_le_mul_left hcle hpow) (not_le.mpr hqM)

end BakerDeMarcoDAO
