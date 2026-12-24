/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesicDerivative

/-!
# Tangent frames over the half ball

§5. Work over all ordered orthonormal tangent frames,
without choosing an orientation of the surface. The two columns of the
frame lie in a fixed compact set.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "K" => closedBall (0 : E3) (1 / 2)

/-- The compact set on which the position and trace errors are estimated. -/
@[expose] noncomputable def fluxFrames : Set Data :=
  ((K ×ˢ sphere (0 : E3) 1) ×ˢ closedBall (0 : Fin 2 → E3) 1) ∩
    {z : Data | Orthonormal ℝ z.2} ∩ {z : Data | ∀ i, ⟪z.1.2,z.2 i⟫ = 0}

theorem flux_frames_compact : IsCompact fluxFrames := by
  have hv (i : Fin 2) : Continuous (fun z : Data => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  unfold fluxFrames
  refine ((((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod
    (isCompact_closedBall _ _)).inter_right ?_).inter_right ?_
  · simp_rw [orthonormal_iff_ite]
    rw [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq ((hv i).inner (hv j)) continuous_const
  · rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_fst.snd.inner (hv i)) continuous_const

theorem flux_frames_mem {x n : E3} {e : Fin 2 → E3} (hx : x ∈ K) (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) : ((x,n),e) ∈ fluxFrames := by
  have hne : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (he.1 i).le
  exact ⟨⟨⟨⟨hx,mem_sphere_zero_iff_norm.mpr hn⟩,
    mem_closedBall_zero_iff.mpr hne⟩,he⟩,ht⟩

end RemovableSingularityLean.IntrinsicFlux
