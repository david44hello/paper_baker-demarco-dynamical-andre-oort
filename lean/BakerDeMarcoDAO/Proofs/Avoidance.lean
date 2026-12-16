-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Simultaneous avoidance by entire cycles

The exceptional set is allowed to contain whole coordinate lines. We need the
finite intersection property only on lines through a point already outside it.
-/

public section
namespace OrbitSelection

open Function Set

variable {X ι : Type*}

theorem finite_cycle (f : X → X) (p : X) : {x | x ∈ periodicOrbit f p}.Finite := by
  simp only [periodicOrbit_def, Cycle.mem_coe_iff]
  exact List.finite_toSet _

/-- Deleting all cycles meeting a finite set still leaves an admissible point. -/
theorem cycle_avoiding {f : X → X} {D B : Set X}
    (hD : D.Infinite) (hp : D ⊆ periodicPts f) (hB : B.Finite) :
    ∃ p ∈ D, ∀ x ∈ periodicOrbit f p, x ∉ B := by
  obtain ⟨p, h, hn⟩ := hD.exists_notMem_finite
    (hB.biUnion fun x _ => finite_cycle f x)
  refine ⟨p, h, fun x hx hb => hn (mem_iUnion₂.mpr ⟨x, hb, ?_⟩)⟩
  obtain ⟨n, rfl⟩ := (mem_periodicOrbit_iff (hp h)).mp hx
  change p ∈ periodicOrbit f (f^[n] p)
  rw [periodicOrbit_apply_iterate_eq (hp h)]
  exact self_mem_periodicOrbit (hp h)

variable [Fintype ι] [DecidableEq ι]

/-- A finite box remains disjoint from the exceptional set after replacing
any one side by a suitable entire cycle. -/
theorem enlarge_box {f : X → X} {D : Set X} {E : Set (ι → X)}
    (hD : D.Infinite) (hp : D ⊆ periodicPts f)
    (hline : ∀ x ∉ E, ∀ i, {z | update x i z ∈ E}.Finite)
    (B : ι → Set X) (hB : ∀ i, (B i).Finite)
    (hgood : ∀ x, (∀ i, x i ∈ B i) → x ∉ E) (i : ι) (hne : (B i).Nonempty) :
    ∃ p ∈ D, ∀ y : ι → X, (∀ j, y j ∈ update B i {z | z ∈ periodicOrbit f p} j) → y ∉ E := by
  have hbad := (Set.Finite.pi' hB).biUnion (fun x hx => hline x (hgood x hx) i)
  obtain ⟨p, h, havoid⟩ := cycle_avoiding hD hp hbad
  obtain ⟨a, ha⟩ := hne
  refine ⟨p, h, fun y hy he => havoid (y i) (by simpa using hy i) ?_⟩
  refine mem_iUnion₂.mpr ⟨update y i a, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simpa [hji] using ha
    · simpa [hji] using hy j
  · change update (update y i a) i (y i) ∈ E
    simpa using he

/-- Given infinitely many eligible periodic points in each coordinate, select
one from each so the *full product* of their orbits avoids the exceptional
set. The dynamics and periods need not be the same in different coordinates. -/
theorem product_avoiding (f : ι → X → X) (D : ι → Set X) (E : Set (ι → X))
    (hD : ∀ i, (D i).Infinite) (hp : ∀ i, D i ⊆ periodicPts (f i))
    (hproper : ∃ x, x ∉ E)
    (hline : ∀ x ∉ E, ∀ i, {z | update x i z ∈ E}.Finite) :
    ∃ p : ι → X, (∀ i, p i ∈ D i) ∧
      ∀ y : ι → X, (∀ i, y i ∈ periodicOrbit (f i) (p i)) → y ∉ E := by
  have step (s : Finset ι) :
      ∃ B : ι → Set X, (∀ i, (B i).Finite) ∧ (∀ i, (B i).Nonempty) ∧
        (∀ x, (∀ i, x i ∈ B i) → x ∉ E) ∧
        ∀ i ∈ s, ∃ p ∈ D i, B i = {z | z ∈ periodicOrbit (f i) p} := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, ha⟩ := hproper
      refine ⟨fun i => {a i}, fun i => finite_singleton _, fun i => ⟨a i, rfl⟩, ?_, by simp⟩
      intro x hx
      exact (show x = a from funext fun i => hx i) ▸ ha
    | @insert i s hi ih =>
      obtain ⟨B, hB, hne, hgood, hs⟩ := ih
      obtain ⟨p, h, hnew⟩ := enlarge_box (hD i) (hp i) hline B hB hgood i (hne i)
      refine ⟨update B i {z | z ∈ periodicOrbit (f i) p}, ?_, ?_, hnew, ?_⟩
      · intro j
        by_cases he : j = i
        · subst j
          rw [update_self]
          exact finite_cycle _ _
        · rw [update_of_ne he]
          exact hB j
      · intro j
        by_cases he : j = i
        · subst j
          rw [update_self]
          exact ⟨p, self_mem_periodicOrbit (hp i h)⟩
        · rw [update_of_ne he]
          exact hne j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨p, h, update_self ..⟩
        · rw [update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj))]
          exact hs j hj
  obtain ⟨B, _, _, hgood, hs⟩ := step Finset.univ
  choose p hmem heq using fun i => hs i (Finset.mem_univ i)
  refine ⟨p, hmem, fun y hy => hgood y fun i => ?_⟩
  rw [heq i]
  exact hy i

/-- Once the base tuple has finite range and never meets a whole fiber,
the last coordinate has finite range as well. Only the tail is needed. -/
theorem finite_orbit_of_fibers {Y : Type*} (base : ℕ → Y) (last : ℕ → X)
    (R : Y → Set X) (start : ℕ)
    (hb : (range fun n => base (start + n)).Finite)
    (hf : ∀ n, (R (base (start + n))).Finite)
    (he : ∀ n, last (start + n) ∈ R (base (start + n))) :
    (range last).Finite := by
  have htail := hb.biUnion (t := R) (by rintro _ ⟨n, rfl⟩; exact hf n)
  refine ((Set.finite_lt_nat start |>.image last).union htail).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n start with h | h
  · exact Or.inl ⟨n, h, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Or.inr (mem_iUnion₂.mpr ⟨_, ⟨k, rfl⟩, he k⟩)

end OrbitSelection
