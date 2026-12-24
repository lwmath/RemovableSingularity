/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeChart
import RemovableSingularityLean.LocalGeometry.TSTransitionBase
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.LocalGeometry.JOJoint

/-!
# The two normal dependent coefficients in the operator estimate

§6. Both the vertical Hessian and the extra
multiplier are continuous on the surface even if the chosen
normal is discontinuous. Use one local normal for the pair.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Manifold Real LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold Bundle Topology

local notation "I₃" => 𝓘(ℝ, E3)
local notation "D" => closedBall (0:E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_cube_continuous (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : D ⊆ φ.target)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S (ball (0:E3) 1 \ {0}))
    {g : E3 × E3 × E3 → ℝ}
    (hg : ∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
      ContDiffAt ℝ 1 g (x,v,n) ∧ g (x,v,-n) = g (x,v,n)) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    let q := fun x => g (x,‖x‖⁻¹ • x,ν x)
    ContinuousOn q S ∧ ContinuousOn P S := by
  intro F ν P q
  let u := fun x : E3 => ‖x‖⁻¹ • x
  have hu (x) (hx : x ∈ S) : ‖u x‖ = 1 := by
    have hne : x ≠ 0 := (hp.1 hx).2
    exact NormedSpace.norm_normalize hne
  have hboth : ContinuousOn (fun x => (q x,P x)) S := by
    intro x hx
    obtain ⟨f,V,hV,_,hc,hn,hN⟩ := exists_gap_local_normal hs hx
    let n := gapLocalNormal f
    have hν : ‖n x‖ = 1 := hn _ (mem_of_mem_nhds hV)
    have hne : x ≠ 0 := (hp.1 hx).2
    have huc : ContinuousAt u x :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
    have hnc : ContinuousAt n x := hc.continuousOn.continuousAt hV
    have hgc := (hg _ (mem_ball_zero_iff.mp (hp.1 hx).1) _ _ (hu _ hx) hν).1.continuousAt
    have hF : ContDiffAt ℝ 3 (Function.uncurry F) (x,n x) :=
      contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
        (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx).1))
        (norm_ne_zero_iff.mp (hν.trans_ne one_ne_zero))
    have h₁ : ContinuousAt (fun z => g (z,u z,n z)) x :=
      hgc.comp (f := fun z => (z,u z,n z)) (continuousAt_id.prodMk (huc.prodMk hnc))
    have h₂ : ContinuousAt (fun z => joP F (z,n z)) x :=
      (joP_diff hF).continuousAt.comp (f := fun z => (z,n z)) (continuousAt_id.prodMk hnc)
    refine (h₁.prodMk h₂).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hV] with y hy hy'
    obtain ⟨a,ha,ha'⟩ := exists_tangent_equation hs hy
    have hflip : n y = ν y ∨ n y = -ν y := by
      unfold ν n
      rw [ha',ts_flip_normal hy (hN y ⟨hy,hy'⟩).1 ha]
      split <;> simp
    change (g (y,u y,ν y),joP F (y,ν y)) = (g (y,u y,n y),joP F (y,n y))
    rcases hflip with heq|heq
    · rw [heq]
    have hh : ∀ z (t : ℝ), F y (t • z) = |t| * F y z := chartIntegrand_smul φ hG y
    rw [heq,(hg _ (mem_ball_zero_iff.mp (hp.1 hy).1) _ _ (hu _ hy)
      (norm_gapBaseNormal hs hy)).2,tube_hessian_even hh]
  exact ⟨hboth.fst,hboth.snd⟩

end RemovableSingularityLean.Weights
