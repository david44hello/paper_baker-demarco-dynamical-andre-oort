-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Proofs.Avoidance
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Landing on continued cycles

This part of the converse uses only a contraction on a complete target box,
the inverse identities, and avoidance on the continued cycles. The existence
of this analytic data in the family is a separate input.
-/

public section
namespace OrbitSelection
open Function Set
open scoped NNReal

variable {ι J X S Z : Type*} [Fintype ι]

/-- Landing on periodic points makes the whole tuple range finite. -/
theorem finite_tuple_tail (f : X → X) (a p : ι → X) (N : ℕ)
    (hp : ∀ i, p i ∈ periodicPts f) (hland : ∀ i, f^[N] (a i) = p i) :
    (range fun n : ℕ => fun i => f^[N + n] (a i)).Finite := by
  apply (Set.Finite.pi' (fun i => finite_cycle f (p i))).subset
  rintro _ ⟨n, rfl⟩ i
  change f^[N + n] (a i) ∈ periodicOrbit f (p i)
  rw [Nat.add_comm, iterate_add_apply, hland]
  exact iterate_mem_periodicOrbit (hp i) n

/-- The entire orbit is finite if one iterate lands on a cycle. -/
theorem finite_of_landing (f : X → X) (a p : X) (N : ℕ)
    (hp : p ∈ periodicPts f) (hland : f^[N] a = p) :
    (range fun n : ℕ => f^[n] a).Finite := by
  apply finite_orbit_of_fibers (fun _ => ()) _ (fun _ => {x | x ∈ periodicOrbit f p}) N
  · exact (finite_singleton ()).subset (by rintro _ ⟨n, rfl⟩; rfl)
  · exact fun _ => finite_cycle _ _
  · intro n
    change f^[N + n] a ∈ periodicOrbit f p
    rw [Nat.add_comm, iterate_add_apply, hland]
    exact iterate_mem_periodicOrbit hp n

/-- On a complete box, the composition of the inverse branch and the
continued cycle map has a fixed point. At this parameter all basis marks and
all extra marks have finite forward orbit. -/
theorem finite_orbits_of_contraction [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
    (U : Set S) (f : S → X → X) (a : S → ι → X) (b : S → J → X)
    (R : S → J → (ι → X) → Set X) (N : ℕ)
    (branch : Z → S) (coord : Z → ι → X) (cont : S → Z) {k : ℝ≥0}
    (hcontract : ContractingWith k (cont ∘ branch))
    (hu : ∀ z, branch z ∈ U)
    (hinv : ∀ z i, (f (branch z))^[N] (a (branch z) i) = coord z i)
    (hper : ∀ s ∈ U, ∀ i, coord (cont s) i ∈ periodicPts (f s))
    (havoid : ∀ s ∈ U, ∀ x : ι → X, (∀ i, x i ∈ periodicOrbit (f s) (coord (cont s) i)) →
      ∀ j, (R s j x).Finite)
    (hrel : ∀ s ∈ U, ∀ j n, (f s)^[n] (b s j) ∈ R s j (fun i => (f s)^[n] (a s i))) :
    ∃ s ∈ U, (∀ i, (range fun n : ℕ => (f s)^[n] (a s i)).Finite) ∧
      ∀ j, (range fun n : ℕ => (f s)^[n] (b s j)).Finite := by
  let z := ContractingWith.fixedPoint (cont ∘ branch) hcontract
  let s := branch z
  have hz : cont s = z := hcontract.fixedPoint_isFixedPt
  have hs : s ∈ U := hu z
  have hland (i : ι) : (f s)^[N] (a s i) = coord (cont s) i := by
    rw [hz]
    exact hinv z i
  refine ⟨s, hs, fun i => finite_of_landing _ _ _ _ (hper s hs i) (hland i), fun j => ?_⟩
  refine finite_orbit_of_fibers (fun n i => (f s)^[n] (a s i)) _ (R s j) N
    (finite_tuple_tail _ _ _ _ (hper s hs) hland) ?_ (fun n => hrel s hs j (N + n))
  intro n
  apply havoid s hs
  intro i
  rw [Nat.add_comm, iterate_add_apply, hland]
  exact iterate_mem_periodicOrbit (hper s hs i) n

end OrbitSelection
