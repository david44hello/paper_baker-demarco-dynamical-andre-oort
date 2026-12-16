-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Proofs.Landing

public section
namespace BakerDeMarcoDAO
open Function Set
open scoped NNReal

theorem sec10_landing_proved {ι J X S Z : Type*} [Fintype ι]
    [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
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
      ∀ j, (range fun n : ℕ => (f s)^[n] (b s j)).Finite :=
  OrbitSelection.finite_orbits_of_contraction U f a b R N branch coord cont
    hcontract hu hinv hper havoid hrel

end BakerDeMarcoDAO
