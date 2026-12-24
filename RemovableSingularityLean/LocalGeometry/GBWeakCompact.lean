/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-!
# Weak limits in a real Hilbert space

For the weak compactness step at §2, apply Riesz representation to
the pullback of a bidual functional. A point of weak accumulation inherits
all convergent pairings and the convex constraints on the approximants.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem isCompact_weak_image_of_convex {s : Set E} (hc : Convex ℝ s)
    (hclosed : IsClosed s) (hb : Bornology.IsBounded s) :
    IsCompact (toWeakSpace ℝ E '' s) := by
  have hc' := hc.toWeakSpace_closure ℝ
  rw [hclosed.closure_eq] at hc'
  rw [hc']
  apply NormedSpace.isCompact_closure_of_isBounded
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
  intro L _
  let D : E →L[ℝ] StrongDual ℝ E :=
    (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let l : StrongDual ℝ E := (WeakDual.toStrongDual L).comp D
  refine ⟨toWeakSpace ℝ E ((toDual ℝ E).symm l), ?_⟩
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro f
  change NormedSpace.inclusionInDoubleDualWeak ℝ E _ f = L f
  obtain ⟨x, rfl⟩ := (toDual ℝ E).surjective f
  change ⟪x, (toDual ℝ E).symm l⟫ = l x
  rw [real_inner_comm, toDual_symm_apply]

/-- A common representative in a bounded closed convex set for all
limiting inner products of a family eventually in the set. -/
theorem exists_inner_limit_of_convex {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : Set E} (hc : Convex ℝ s) (hclosed : IsClosed s) (hb : Bornology.IsBounded s)
    (u : ι → E) (hu : ∀ᶠ i in l, u i ∈ s) :
    ∃ v ∈ s, ∀ (w : E) (b : ℝ), Tendsto (fun i => ⟪w, u i⟫) l (𝓝 b) → ⟪w, v⟫ = b := by
  have hK := isCompact_weak_image_of_convex hc hclosed hb
  obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := hK.exists_mapClusterPt (u := fun i => toWeakSpace ℝ E (u i))
    (f := l) (le_principal_iff.mpr (hu.mono fun i hi => mem_image_of_mem _ hi))
  refine ⟨v, hv, fun w b ht => ?_⟩
  have he : Continuous (fun x : WeakSpace ℝ E => ⟪w, (toWeakSpace ℝ E).symm x⟫) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (toDual ℝ E w)
  apply eq_of_nhds_neBot
  exact ClusterPt.map (X := WeakSpace ℝ E)
    (f := fun x => ⟪w, (toWeakSpace ℝ E).symm x⟫)
    h he.continuousAt (tendsto_map'_iff.mpr ht)

end RemovableSingularityLean.LocalGeometry
