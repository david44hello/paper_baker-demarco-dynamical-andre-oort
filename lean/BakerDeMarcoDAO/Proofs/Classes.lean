-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Mathlib.Data.Fintype.Pigeonhole

public section
namespace BakerDeMarcoDAO

theorem sec10_two_in_one_class_proved {ι : Type*} (wandering : ι → Prop) (R : ι → ι → Prop)
    (hsymm : ∀ a b, wandering a → wandering b → R a b → R b a)
    (htrans : ∀ a b c, wandering a → wandering b → wandering c → R a b → R b c → R a c)
    (r : ℕ) (c : Fin r → ι) (hc : ∀ i, wandering (c i))
    (hbasis : ∀ b, wandering b → ∃ i, R (c i) b) (p : Fin (r + 1) → ι) :
    (∃ i, ¬ wandering (p i)) ∨ ∃ i j, i ≠ j ∧ R (p i) (p j) := by
  by_cases hw : ∃ i, ¬ wandering (p i)
  · exact Or.inl hw
  push Not at hw
  choose tag htag using fun i => hbasis (p i) (hw i)
  have hcard : Fintype.card (Fin r) < Fintype.card (Fin (r + 1)) := by simp
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt tag hcard
  refine Or.inr ⟨i, j, hij, htrans _ (c (tag i)) _ (hw i) (hc _) (hw j)
    (hsymm _ _ (hc _) (hw i) (htag i)) ?_⟩
  rw [he]
  exact htag j

end BakerDeMarcoDAO
