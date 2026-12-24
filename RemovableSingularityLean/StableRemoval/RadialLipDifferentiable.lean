/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialFlux
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import Mathlib.Analysis.Calculus.Rademacher
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Relative differentiability of the last test

§7. On each coordinate disk use Rademacher for the
pullback, then compose with the smooth inverse chart. The conclusion
holds for the radial measure by absolute continuity.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem radial_lip_differentiable {S : Set E3} {N : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ J, LipschitzOnWith J f S) :
    ∀ᵐ y ∂(μ).restrict S, DifferentiableWithinAt ℝ f S y := by
  obtain ⟨_,hf⟩ := hl
  have hcov : ∀ y ∈ S, ∃ p : SVPatch S N, y ∈ p.O := by
    have h := sv_cover hs isOpen_univ (N := N) (by simpa using hc) (by simpa using hn)
    rw [inter_univ] at h
    exact h
  rw [radialMeasure,restrict_withDensity (measurableSet_gap_surface hs)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_restrict_of_open_cover (O := fun p : SVPatch S N => p.O) (fun p => p.ho)
    (fun y hy => mem_iUnion.mpr (hcov y hy))
  intro p
  let s := ball (0 : Plane) p.r
  have hp : ContDiffOn ℝ 2 p.X (closedBall 0 p.r) := fun x hx => (p.hc x hx).contDiffWithinAt
  have hsub : s ⊆ closedBall 0 p.r := ball_subset_closedBall
  obtain ⟨L,hL⟩ := hp.exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hX : MapsTo p.X s S := fun _ hx => (sv_patch_mem p hx).1
  rw [p.hiso]
  apply (ae_gap_image_iff isOpen_ball ((sv_patch_inj p).mono hsub)
    (hp.mono hsub) (fun x hx => p.hi x (hsub hx)) _).mpr
  have hh := ((hf.comp (hL.mono hsub) hX).ae_differentiableWithinAt_of_mem
    («μ» := volume)).filter_mono (gapParamArea_ac p.X s).ae_le
  filter_upwards [hh,ae_restrict_mem isOpen_ball.measurableSet] with x hd hx
  have hu : DifferentiableAt ℝ (f ∘ p.X) (p.Q (p.X x)) := by
    rw [p.hinv x (hsub hx)]
    exact (hd hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hv : p.X '' s ∈ 𝓝[S] (p.X x) := by
    unfold s
    rw [← p.hiso]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds (sv_patch_mem p hx).2))
  refine (hu.comp _ (p.hQ.differentiable one_ne_zero _)).differentiableWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ (hX hx)
  filter_upwards [hv] with z hz
  obtain ⟨t,ht,rfl⟩ := hz
  simp only [Function.comp_apply,p.hinv t (hsub ht)]

end RemovableSingularityLean.StableRemoval
