-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Logic.Function.Iterate

/-!
# Definitions

The single definition used by the statements: a point is preperiodic for a self-map when two
distinct iterates agree at it, that is, when its forward orbit is finite.
-/

@[expose] public section

namespace BakerDeMarcoDAO

/-- `x` is preperiodic for `f`: two distinct iterates agree, `f^[m] x = f^[n] x` with `m < n`. -/
def IsPreperiodic {α : Type*} (f : α → α) (x : α) : Prop :=
  ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x

end BakerDeMarcoDAO
