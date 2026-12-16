-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BakerDeMarcoDAO.Proofs.PolynomialFibers
public import BakerDeMarcoDAO.Defs.Core

public section
namespace BakerDeMarcoDAO

open Function Set OrbitSelection

theorem preperiodic_of_finite_range {X : Type*} {f : X → X} {x : X}
    (hf : (range fun n : ℕ => f^[n] x).Finite) : IsPreperiodic f x := by
  by_contra h
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => f^[n] x) ?_) hf
  intro m n he
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (h ⟨m, n, hlt, he⟩).elim
  · rfl
  · exact (h ⟨n, m, hgt, he.symm⟩).elim

theorem sec10_whole_fiber_avoidance_proved {K : Type*} [Field K] {r : ℕ} (g : Fin r → K → K)
    (P : Fin r → Set K) (hP : ∀ i, (P i).Infinite)
    (hper : ∀ i, ∀ p ∈ P i, ∃ n, 0 < n ∧ (g i)^[n] p = p)
    (Q : MvPolynomial (Fin r) K) (hQ : Q ≠ 0) :
    ∃ p : Fin r → K, (∀ i, p i ∈ P i) ∧
      ∀ n : Fin r → ℕ, MvPolynomial.eval (fun i => (g i)^[n i] (p i)) Q ≠ 0 := by
  have hp (i) : P i ⊆ periodicPts (g i) := fun p h => hper i p h
  let E := {x | MvPolynomial.eval x Q = 0}
  have hproper : ∃ x, x ∉ E := by
    by_contra! h
    apply hQ
    apply MvPolynomial.funext_set P hP
    intro x _
    rw [map_zero]
    exact h x
  obtain ⟨p, hm, ha⟩ := product_avoiding g P E hP hp hproper
    (fun x hx i => finite_line_zeros Q x hx i)
  exact ⟨p, hm, fun n => ha _ fun i => iterate_mem_periodicOrbit (hp i (hm i)) (n i)⟩

theorem sec10_extra_orbit_finite_proved {Z W : Type*} (z : ℕ → Z) (hz : (Set.range z).Finite)
    (fib : Z → Set W) (hfib : ∀ n, (fib (z n)).Finite) (g : W → W) (w : W)
    (hw : ∀ n, g^[n] w ∈ fib (z n)) :
    IsPreperiodic g w := by
  apply preperiodic_of_finite_range
  apply (hz.biUnion (t := fib) (by rintro _ ⟨n, rfl⟩; exact hfib n)).subset
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion₂.mpr ⟨_, ⟨n, rfl⟩, hw n⟩

end BakerDeMarcoDAO
