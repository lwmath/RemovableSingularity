/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEnvelope

/-!
# Weighted centers along an intrinsic minimizing segment

§5. A minimizing center at the endpoint also minimizes
at the intermediate point. Any competing minimizer there gives
equality in the triangle inequality and remains optimal at the endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "D" => intrinsicEDist

variable {S P : Set E3} {d k : ℝ} {p x y : E3}

theorem flux_segment (hp : p ∈ P) (hf : D S p x < ⊤)
    (hseg : D S p y + D S y x = D S p x)
    (hx : fluxEnvelope S P d k x = fluxCost S d k p x) :
    fluxEnvelope S P d k y = fluxCost S d k p y ∧
      ∀ q ∈ P, fluxEnvelope S P d k y = fluxCost S d k q y →
        fluxEnvelope S P d k x = fluxCost S d k q x ∧ D S q x = D S q y + D S y x := by
  have ht : D S y x ≠ ⊤ :=
    ((le_add_of_nonneg_left bot_le).trans_lt (hseg.trans_lt hf)).ne
  have he : fluxEnvelope S P d k x = fluxCost S d k p y + D S y x := by
    rw [hx,fluxCost,fluxCost,add_assoc,hseg]
  have hy : fluxEnvelope S P d k y = fluxCost S d k p y := by
    refine le_antisymm (iInf₂_le p hp) ((ENNReal.add_le_add_iff_right ht).mp ?_)
    rw [← he]
    exact flux_envelope_step S P d k x y
  refine ⟨hy,?_⟩
  intro q hq hqy
  rw [← hy,hqy] at he
  have hqx : fluxEnvelope S P d k x = fluxCost S d k q x := by
    refine le_antisymm (iInf₂_le q hq) ?_
    rw [he,fluxCost,fluxCost,add_assoc]
    exact add_le_add_right (intrinsicEDist_triangle S q y x) _
  refine ⟨hqx,?_⟩
  rw [hqx,fluxCost,fluxCost,add_assoc] at he
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp he

theorem flux_segment_unique (hp : p ∈ P) (hf : D S p x < ⊤)
    (hseg : D S p y + D S y x = D S p x)
    (hx : fluxEnvelope S P d k x = fluxCost S d k p x)
    (hu : ∀ q ∈ P, fluxEnvelope S P d k x = fluxCost S d k q x → q = p) :
    fluxEnvelope S P d k y = fluxCost S d k p y ∧
      ∀ q ∈ P, fluxEnvelope S P d k y = fluxCost S d k q y → q = p := by
  obtain ⟨hy,hq⟩ := flux_segment hp hf hseg hx
  exact ⟨hy,fun q h h' => hu q h (hq q h h').1⟩

end RemovableSingularityLean.IntrinsicFlux
