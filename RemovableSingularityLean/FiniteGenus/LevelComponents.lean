/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.EulerEstimate
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Components of a level rim away from the original boundary

§3. Retain the whole of each component missing the outer
rim. The retained components form a compact open submanifold of the
level rim, even when no component survives.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Topology

/-- Select precisely the components disjoint from Γ. Their union inherits
the charts of V, and each component is unchanged inside this union. -/
theorem interior_level_components {K : Type} [MetricSpace K] {V : Set K}
    (Γ : Set K) (hc : IsCompact V) (ht : Nonempty (ChartedSpace ℝ V)) :
    ∃ C : Set K, C ⊆ V ∧ Disjoint C Γ ∧ IsCompact C ∧
      IsOpen ((Subtype.val : V → K) ⁻¹' C) ∧ Nonempty (ChartedSpace ℝ C) ∧
      ∀ x ∈ V, Disjoint (connectedComponentIn V x) Γ →
        x ∈ C ∧ connectedComponentIn C x = connectedComponentIn V x := by
  let : ChartedSpace ℝ V := ht.some
  have : LocallyConnectedSpace V := ChartedSpace.locallyConnectedSpace ℝ V
  have : CompactSpace V := isCompact_iff_compactSpace.mp hc
  let D := fun x : V => connectedComponentIn V x.val
  have hl : IsLocallyConstant D := by
    apply IsLocallyConstant.of_constant_on_connected_components
    intro x y hy
    have hxy : y.val ∈ connectedComponentIn V x.val := by
      rw [connectedComponentIn_eq_image x.property]
      exact ⟨y, hy, rfl⟩
    exact (connectedComponentIn_eq hxy).symm
  let A := {T : Set K | Disjoint T Γ}
  let B := D ⁻¹' A
  have hb : IsClopen B := ⟨⟨hl Aᶜ⟩, hl A⟩
  let C := Subtype.val '' B
  have hsub : C ⊆ V := image_subset_iff.mpr fun x _ => x.property
  refine ⟨C, hsub, ?_, hb.isClosed.isCompact.image continuous_subtype_val, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact disjoint_left.mp (show Disjoint (D x) Γ from hx) (mem_connectedComponentIn x.property)
  · unfold C
    rw [preimage_image_eq _ Subtype.val_injective]
    exact hb.isOpen
  · let U : TopologicalSpace.Opens V := ⟨B, hb.isOpen⟩
    let : ChartedSpace ℝ B := inferInstanceAs (ChartedSpace ℝ U)
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage B).chartedSpace⟩
  · intro x hx hd
    refine ⟨⟨⟨x, hx⟩, hd, rfl⟩, (connectedComponentIn_mono x hsub).antisymm ?_⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) ?_
    intro y hy
    have hdy : Disjoint (connectedComponentIn V y) Γ := (connectedComponentIn_eq hy) ▸ hd
    exact ⟨⟨y, connectedComponentIn_subset V x hy⟩, hdy, rfl⟩

end RemovableSingularityLean.FiniteGenus
