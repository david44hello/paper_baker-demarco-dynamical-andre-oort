-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The arithmetic exclusion in a weak limit of orbit averages

Normalize the measures to probabilities. The logarithmic proximity is
allowed to take the value infinity, so its bound must survive passage to
the weak limit. We use truncations, open superlevel sets and Fatou's lemma.
-/

public section
namespace BakerDeMarcoDAO

open Filter MeasureTheory Topology Set
open scoped ENNReal

section Limits
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

private theorem clipped_portmanteau
    (ν : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hlim : Tendsto ν atTop (𝓝 μ))
    (g : Ω → ℝ≥0∞) (hg : LowerSemicontinuous g) (hfin : ∀ x, g x ≠ ∞) :
    (∫⁻ x, g x ∂(μ : Measure Ω)) ≤
      liminf (fun n => ∫⁻ x, g x ∂(ν n : Measure Ω)) atTop := by
  let v (x : Ω) := (g x).toReal
  have hlevel (t : ℝ) : IsOpen {x | t < v x} := by
    rcases lt_or_ge t 0 with ht | ht
    · have he : {x | t < v x} = univ :=
        eq_univ_of_forall fun x => ht.trans_le ENNReal.toReal_nonneg
      rw [he]
      exact isOpen_univ
    · have he : {x | t < v x} = g ⁻¹' Ioi (ENNReal.ofReal t) :=
        Set.ext fun x => (ENNReal.ofReal_lt_iff_lt_toReal ht (hfin x)).symm
      rw [he]
      exact hg.isOpen_preimage _
  have hlayer (m : Measure Ω) :
      (∫⁻ x, g x ∂m) = ∫⁻ t in Ioi (0 : ℝ), m {x | t < v x} := by
    have hm := lintegral_eq_lintegral_meas_lt (f := v) m
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hg.measurable.ennreal_toReal.aemeasurable
    simpa only [v, ENNReal.ofReal_toReal, hfin, ne_eq, not_false_eq_true] using hm
  simp_rw [hlayer]
  refine le_trans (b := ∫⁻ t in Ioi (0 : ℝ), liminf
    (fun i => (ν i : Measure Ω) {x | t < v x}) atTop) ?_ ?_
  · exact lintegral_mono fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      hlim (hlevel t)
  · exact lintegral_liminf_le fun i =>
      Antitone.measurable fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx

/-- An eventual bound on the expectations of a nonnegative, possibly
infinite, lower semicontinuous function passes to the weak limit. -/
theorem weak_limit_proximity_bound
    (ν : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω)
    (hlim : Tendsto ν atTop (𝓝 μ))
    (ℓ : Ω → ℝ≥0∞) (hl : LowerSemicontinuous ℓ) (C : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, (∫⁻ x, ℓ x ∂(ν n : Measure Ω)) ≤ C) :
    (∫⁻ x, ℓ x ∂(μ : Measure Ω)) ≤ C := by
  let g (k : ℕ) (x : Ω) := ℓ x ⊓ (k : ℝ≥0∞)
  have hg (k : ℕ) : LowerSemicontinuous (g k) :=
    hl.inf continuous_const.lowerSemicontinuous
  have hmono : Monotone g :=
    fun _ _ h x => inf_le_inf_left _ (Nat.cast_le.mpr h)
  have he : ℓ = fun x => ⨆ k, g k x := by
    funext x
    simp only [g, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [he, lintegral_iSup (fun k => (hg k).measurable) hmono]
  apply iSup_le
  intro k
  have hfin (x : Ω) : g k x ≠ ∞ :=
    (lt_of_le_of_lt inf_le_right (ENNReal.natCast_lt_top k)).ne
  refine (clipped_portmanteau ν μ hlim (g k) (hg k) hfin).trans ?_
  apply liminf_le_of_frequently_le'
  exact (hbound.mono fun _ h => (lintegral_mono (fun _ => inf_le_left)).trans h).frequently

end Limits

/-- Uniform control of the proximity integral excludes charge on its
infinite locus even after weak limits of Cesàro averages. -/
theorem sec8_divisor_exclusion_proved {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    (ν σ : ℕ → ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω) (M : ℕ → ℕ)
    (havg : ∀ k, (σ k : Measure Ω) =
      (M k : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (M k), (ν n : Measure Ω))
    (hlim : Tendsto σ atTop (𝓝 μ))
    (ℓ : Ω → ℝ≥0∞) (hl : LowerSemicontinuous ℓ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ n, (∫⁻ x, ℓ x ∂(ν n : Measure Ω)) ≤ C) :
    (∫⁻ x, ℓ x ∂(μ : Measure Ω)) ≤ C ∧ (μ : Measure Ω) {x | ℓ x = ∞} = 0 := by
  have havg_bound (k : ℕ) : (∫⁻ x, ℓ x ∂(σ k : Measure Ω)) ≤ C := by
    rw [havg k, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
    calc
      _ ≤ (M k : ℝ≥0∞)⁻¹ * ∑ _n ∈ Finset.range (M k), C :=
        mul_le_mul_right (Finset.sum_le_sum fun n _ => hbound n) _
      _ = (M k : ℝ≥0∞)⁻¹ * (M k : ℝ≥0∞) * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ C := by simpa using mul_le_mul_left (ENNReal.inv_mul_le_one (M k : ℝ≥0∞)) C
  have h := weak_limit_proximity_bound σ μ hlim ℓ hl C (Eventually.of_forall havg_bound)
  exact ⟨h, measure_eq_top_of_lintegral_ne_top hl.measurable.aemeasurable
    (ne_top_of_le_ne_top hC h)⟩

end BakerDeMarcoDAO
