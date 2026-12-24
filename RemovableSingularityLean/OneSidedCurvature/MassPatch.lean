/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEquation
public import RemovableSingularityLean.Foundations.Variation

/-!
# The local variation tests used by the mass estimate

§4. A test may be taken on a punctured neighborhood
of each regular point. Both the original punctured chart and a patch
which is stationary only on an open region supply these tests.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "B" => ball (0 : E3) 1

@[expose] def massStationary (F : E3 → E3 → ℝ) (S : Set E3) : Prop :=
  ∀ x ∈ S ∩ B, ∃ W : Set E3, IsOpen W ∧ x ∈ W ∧ stationary (N := E3) F S (W \ {x})

variable {F : E3 → E3 → ℝ} {S U : Set E3}

theorem massStationary.of_open (ho : IsOpen U) (hu : S ⊆ U)
    (h : stationary (N := E3) F S U) : massStationary F S := by
  intro x hx
  exact ⟨U,ho,hu hx.1,fun X hX W hW hk hw hs =>
    h X hX W hW hk (hw.trans sdiff_subset) hs⟩

theorem massStationary.of_punctured (h : stationary (N := E3) F S (B \ {0})) :
    massStationary F S := by
  intro x hx
  by_cases he : x = 0
  · subst x
    exact ⟨B,isOpen_ball,hx.2,h⟩
  exact ⟨B \ {0}, isOpen_ball.sdiff isClosed_singleton, ⟨hx.2,he⟩,
    fun X hX W hW hk hw hs => h X hX W hW hk (hw.trans sdiff_subset) hs⟩

end RemovableSingularityLean.OneSidedCurvature
