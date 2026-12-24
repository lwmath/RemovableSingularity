/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Independence of the tangent trace from the frame

Complete each frame by the same unit normal. Apply the ambient mixed
trace identity to the pairing of the first input with the second
after applying the given operator, and cancel the normal entry.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature ContinuousLinearMap
open scoped RealInnerProductSpace

theorem flux_trace_frame {S : Set E3} {x : E3} {e b : Fin 2 → E3}
    (hs : embedded_surface S) (hx : x ∈ S) (he : Orthonormal ℝ e)
    (ht : ∀ i, e i ∈ tangentConeAt ℝ S x) (hb : Orthonormal ℝ b)
    (hu : ∀ i, b i ∈ tangentConeAt ℝ S x) (L : E3 →L[ℝ] E3) :
    (∑ i, ⟪L (e i), e i⟫) = ∑ i, ⟪L (b i), b i⟫ := by
  obtain ⟨g, hg⟩ := hs x hx
  obtain ⟨_, hn, _, ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have htan {v : E3} (hv : v ∈ tangentConeAt ℝ S x) : ⟪gapLocalNormal g x, v⟫ = 0 := by
    rwa [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
  let H := ((compL ℝ (E3 × E3) E3 ℝ).flip (snd ℝ E3 E3)).comp
    ((innerSL ℝ).comp (L.comp (fst ℝ E3 E3)))
  have h := (jo_frame_trace hn he (fun i => htan (ht i)) H).symm.trans
    (jo_frame_trace hn hb (fun i => htan (hu i)) H)
  exact add_right_cancel h

end RemovableSingularityLean.IntrinsicFlux
