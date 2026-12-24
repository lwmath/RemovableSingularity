/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffTest
public import RemovableSingularityLean.OneSidedCurvature.TubeAffCover
import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Lipschitz bounds for the projected normal and its length

§4. A defining equation realizing the prescribed normal
gives a local C¹ extension of the projected normal. Its components and
length are locally Lipschitz, including at zeros of the projection.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S W : Set E3} {N : E3 → E3}

/-- Realize a continuous choice of normal by one local defining equation. -/
theorem tube_tilt_orient (hs : embedded_surface S) (ho : IsOpen W)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) :
    ∀ y ∈ S ∩ W, ∃ d : E3 → ℝ, defines_surface_at 2 d S y ∧
      N =ᶠ[𝓝[S] y] leafNormal d := by
  intro y hy
  obtain ⟨q,d,hyq,_,_,hd⟩ := tube_aff_cover (P := fun _ => (0 : Plane)) (s := 1)
    hs ho hN hn hy continuousAt_const rfl zero_lt_one
  have he : ∀ᶠ z in 𝓝[S] y, defines_surface_at 2 d S z ∧ N z = leafNormal d z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy.2),
      mem_nhdsWithin_of_mem_nhds (q.ho.mem_nhds hyq)] with z hz hzW hzO
    have him : z ∈ (S ∩ W) ∩ q.O := ⟨⟨hz,hzW⟩,hzO⟩
    rw [q.hiso] at him
    obtain ⟨u,hu,rfl⟩ := him
    exact ⟨(hd u (ball_subset_closedBall hu)).1,(hd u (ball_subset_closedBall hu)).2.symm⟩
  exact ⟨d,(he.self_of_nhdsWithin hy.1).1,he.mono fun _ hz => hz.2⟩

private theorem tube_local_lipschitz {y : E3} {f g : E3 → ℝ}
    (he : f =ᶠ[𝓝[S] y] g) {U : Set E3} (hU : U ∈ 𝓝 y) {K : ℝ≥0}
    (hl : LipschitzOnWith K g U) : ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K f ((S ∩ W) ∩ V) := by
  obtain ⟨V,hV,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  refine ⟨V ∩ U,inter_mem hV hU,K,?_⟩
  intro u hu v hv
  have hu' : f u = g u := h ⟨hu.2.1,hu.1.1⟩
  have hv' : f v = g v := h ⟨hv.2.1,hv.1.1⟩
  rw [hu',hv']
  exact hl hu.2.2 hv.2.2

theorem tube_tilt_lip {e : E3} {w : E3 → ℝ} (hs : embedded_surface S) (ho : IsOpen W)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (he : ‖e‖ = 1) (hw : ∀ y ∈ S ∩ W, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) (t : E3) :
    let v := tubeComponent e t w N
    let f := tubeTilt S e w
    (∀ y ∈ S ∩ W, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v ((S ∩ W) ∩ V)) ∧
    (∀ y ∈ S ∩ W, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K f ((S ∩ W) ∩ V)) := by
  intro v f
  have h (y) (hy : y ∈ S ∩ W) :
      (∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v ((S ∩ W) ∩ V)) ∧
      (∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K f ((S ∩ W) ∩ V)) := by
    obtain ⟨d,hd,hEq⟩ := tube_tilt_orient hs ho hN hn y hy
    let L := innerSL ℝ e
    let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - L.smulRight e
    have hw' : ContDiffAt ℝ 2 w (P y) := hw y hy
    have hwa : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e) :=
      P.continuous.continuousAt.eventually (hw'.eventually (by simp))
    let R := leafNormal (graphHeight e w)
    let Y := fun z => svProj (R z) (leafNormal d z)
    have hrep : f =ᶠ[𝓝[S] y] fun z => ‖Y z‖ :=
      (tube_angular_gradient hs hy.1 hd he hwa).1
    have hcomp : v =ᶠ[𝓝[S] y] fun z => ⟪t,Y z⟫ := by
      filter_upwards [hEq] with z hz
      simp only [v,tubeComponent,hz,Y,R]
    have hc : ContDiffAt ℝ 2 (graphHeight e w) y :=
      L.contDiff.contDiffAt.sub (hw'.comp y P.contDiff.contDiffAt)
    have hp : gradient (graphHeight e w) y ≠ 0 := by
      have hu : ⟪gradient (graphHeight e w) y,e⟫ = 1 := inner_gradient_left.trans
        (leaf_axial_derivative (graphHeight_translate he w) (hc.differentiableAt (by decide)))
      intro hz
      rw [hz,inner_zero_left] at hu
      exact zero_ne_one hu
    have hg := jo_grad_contdiff hc
    have hR : ContDiffAt ℝ 1 R y :=
      ((hg.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hg
    have hD : ContDiffAt ℝ 1 (leafNormal d) y :=
      (gap_local_normal_eventually hd).self_of_nhds.1
    have hY : ContDiffAt ℝ 1 Y y := hD.sub ((hR.inner ℝ hD).smul hR)
    have hV : ContDiffAt ℝ 1 (fun z => ⟪t,Y z⟫) y := contDiffAt_const.inner ℝ hY
    obtain ⟨K,U,hU,hk⟩ := hY.exists_lipschitzOnWith
    obtain ⟨_,_,hU',hk'⟩ := hV.exists_lipschitzOnWith
    have hkN : LipschitzOnWith K (fun z => ‖Y z‖) U :=
      LipschitzOnWith.of_dist_le_mul fun x hx z hz =>
        (dist_norm_norm_le _ _).trans (hk.dist_le_mul x hx z hz)
    exact ⟨tube_local_lipschitz hcomp hU' hk',tube_local_lipschitz hrep hU hkN⟩
  exact ⟨fun y hy => (h y hy).1,fun y hy => (h y hy).2⟩

end RemovableSingularityLean.OneSidedCurvature
