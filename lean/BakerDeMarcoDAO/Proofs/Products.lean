-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Square-zero classes and replacement of one factor

Adjoining one square-zero summand gives only a constant and a linear
term. The latter counts the possible positions of the new summand.
-/

public section
namespace BakerDeMarcoDAO
open Finset

private theorem pow_add_square_zero {R : Type*} [CommSemiring R] (a b : R)
    (ha : a ^ 2 = 0) (n : ℕ) :
    (a + b) ^ (n + 1) = b ^ (n + 1) + (n + 1) • (a * b ^ n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ (a+b), ih]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = b ^ (n + 1 + 1) + (n + 1 + 1 : R) * (a * b ^ (n + 1)) +
          (n + 1 : R) * a ^ 2 * b ^ n := by ring
      _ = _ := by rw [ha, mul_zero, zero_mul, add_zero]

private theorem products_insert {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    {s : Finset ι} {j : ι} (hj : j ∉ s) (x : ι → R) (n : ℕ) :
    (∑ t ∈ (insert j s).powersetCard (n + 1), ∏ i ∈ t, x i) =
      (∑ t ∈ s.powersetCard (n + 1), ∏ i ∈ t, x i) +
      x j * ∑ t ∈ s.powersetCard n, ∏ i ∈ t, x i := by
  have hnot (t : Finset ι) (ht : t ∈ s.powersetCard n) : j ∉ t :=
    fun h => hj ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (n + 1)) ((s.powersetCard n).image (insert j)) := by
    rw [disjoint_left]
    intro t ht hm
    obtain ⟨u, _, rfl⟩ := mem_image.mp hm
    exact hj ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  have hi : Set.InjOn (insert j) (↑(s.powersetCard n) : Set (Finset ι)) := by
    intro t ht u hu h
    simpa only [erase_insert (hnot t ht), erase_insert (hnot u hu)]
      using congrArg (fun v : Finset ι => v.erase j) h
  rw [powersetCard_succ_insert hj, sum_union hd, sum_image hi, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht => prod_insert (hnot t ht)

theorem sec8_top_power_of_square_zero_proved {R ι : Type*} [CommSemiring R] (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, x i ^ 2 = 0) (r : ℕ) :
    (∑ i ∈ s, x i) ^ r = r.factorial • ∑ t ∈ s.powersetCard r, ∏ i ∈ t, x i := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert j s hj ih =>
    have hxs (i) (hi : i ∈ s) := hx i (mem_insert_of_mem hi)
    cases r with
    | zero => simp
    | succ r =>
      rw [sum_insert hj, pow_add_square_zero _ _ (hx j (mem_insert_self ..)),
        ih hxs (r+1), ih hxs r, products_insert hj x, Nat.factorial_succ]
      simp only [nsmul_eq_mul, Nat.cast_mul]
      ring

theorem sec9_basis_from_top_product_proved {R ι : Type*} [CommSemiring R] (s : Finset ι) (x : ι → R)
    (hx : ∀ i ∈ s, x i ^ 2 = 0) (r : ℕ) (hne : (∑ i ∈ s, x i) ^ r ≠ 0) :
    ∃ t ⊆ s, t.card = r ∧ ∏ i ∈ t, x i ≠ 0 := by
  rw [sec8_top_power_of_square_zero_proved s x hx r] at hne
  by_contra h
  apply hne
  rw [sum_eq_zero, smul_zero]
  intro t ht
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  exact by_contra fun hn => h ⟨t, hsub, hcard, hn⟩

theorem sec9_mark_enters_product_proved {R ι : Type*} [CommSemiring R] [DecidableEq ι] (φ : R →+ ℝ)
    (s : Finset ι)
    (hs : s.Nonempty) (x : ι → R) (hx : ∀ i ∈ s, x i ^ 2 = 0) (m : R)
    (hpos : 0 < φ ((∑ i ∈ s, x i) ^ (s.card - 1) * m)) :
    ∃ j ∈ s, 0 < φ ((∏ i ∈ s.erase j, x i) * m) := by
  rw [sec8_top_power_of_square_zero_proved s x hx, smul_mul_assoc,
    Finset.sum_mul, map_nsmul, map_sum] at hpos
  by_contra! h
  apply hpos.not_ge
  apply nsmul_nonpos
  apply sum_nonpos
  intro t ht
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  have hlt : t.card < s.card := hcard ▸ Nat.sub_lt (card_pos.mpr hs) (by decide)
  obtain ⟨j, hj, hsub'⟩ := ssubset_iff_exists_subset_erase.mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hlt.ne (congrArg card he)⟩)
  have heq := eq_of_subset_of_card_le hsub' (by rw [card_erase_of_mem hj, hcard])
  rw [heq]
  exact h j hj

end BakerDeMarcoDAO
