/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogLocal
import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Lipschitz bounds for the logarithmic tests

Choose a defining equation with the prescribed orientation near a
point of the window. The shifted height and the regularized square
are positive at this point, so all three factors have local C¹
extensions for arbitrary real exponents.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "B" => ball (0 : E3) 1

private theorem tube_log_restrict {S W : Set E3} {y : E3} {f g : E3 → ℝ}
    (he : f =ᶠ[𝓝[S] y] g) (hc : ContDiffAt ℝ 1 g y) :
    ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K f ((S ∩ W) ∩ V) := by
  obtain ⟨K,U,hU,hk⟩ := hc.exists_lipschitzOnWith
  obtain ⟨V,hV,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  refine ⟨V ∩ U,inter_mem hV hU,K,?_⟩
  intro u hu v hv
  have hu' : f u = g u := h ⟨hu.2.1,hu.1.1⟩
  have hv' : f v = g v := h ⟨hv.2.1,hv.1.1⟩
  rw [hu',hv']
  exact hk hu.2.2 hv.2.2

/-- The weight, the component divided by the square, and the reciprocal
height are locally Lipschitz on each oriented window. -/
theorem tube_log_lip {F : E3 → E3 → ℝ} {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) :
    ∀ {S U W : Set E3} {e : E3} {w : E3 → ℝ} {N : E3 → E3} {τ : ℝ},
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → S ⊆ U → IsOpen W → ContinuousOn N (S ∩ W) →
      (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, 0 < graphHeight e w y + τ) → ∀ (β η : ℝ) (t : E3),
      let s := tubeLogSquare F e w N τ
      let b := tubeLogComponent F e t w N
      let m := tubeLogWeight F e w N τ β η
      let Lip := fun (u : E3 → ℝ) =>
        ∀ y ∈ S ∩ W, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K u ((S ∩ W) ∩ V)
      Lip m ∧ Lip (fun y => b y / s y) ∧ Lip (fun y => (graphHeight e w y + τ)⁻¹) := by
  obtain ⟨_,_,hlocal⟩ := tube_log_local hl hL hh hf hell
  intro S U W e w N τ ho hu he hw hd hm hs hsu hoW hN hn hp β η t s b m Lip
  let H := fun y => graphHeight e w y + τ
  let P := fun (y : E3) (u : E3 → ℝ) =>
    ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K u ((S ∩ W) ∩ V)
  have h (y) (hy : y ∈ S ∩ W) :
      P y m ∧ P y (fun z => b z / s z) ∧ P y (fun z => (H z)⁻¹) := by
    obtain ⟨g,hg,hEq⟩ := tube_tilt_orient hs hoW hN hn y hy
    obtain ⟨hs₀,_,_,_,hA,_⟩ := hlocal ho hu he hw hd hm hs hsu hy.1 hg (hp y hy.1)
    obtain ⟨hc,hr,_,_⟩ := tube_height_jet he hw hd hm (hsu hy.1)
    let R := leafNormal (graphHeight e w)
    let v := fun z => svProj (R z) (leafNormal g z)
    have hne := norm_pos_iff.mp (zero_lt_one.trans_le hr.1)
    have hgrad := jo_grad_contdiff hc
    have hR : ContDiffAt ℝ 1 R y :=
      ((hgrad.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hgrad
    have hg' : ContDiffAt ℝ 1 (leafNormal g) y :=
      (gap_local_normal_eventually hg).self_of_nhds.1
    have hv : ContDiffAt ℝ 1 v y := hg'.sub ((hR.inner ℝ hg').smul hR)
    have hH : ContDiffAt ℝ 1 H y := (hc.of_le (by decide)).add contDiffAt_const
    have hs' : ContDiffAt ℝ 1 (tubeLogSquare F e w (leafNormal g) τ) y :=
      ((hA.clm_apply hv).inner ℝ hv).add (hH.pow 2)
    have hb' : ContDiffAt ℝ 1 (tubeLogComponent F e t w (leafNormal g)) y :=
      contDiffAt_const.inner ℝ (hA.clm_apply hv)
    have hm' : ContDiffAt ℝ 1 (tubeLogWeight F e w (leafNormal g) τ β η) y :=
      (hH.rpow_const_of_ne (p := -β) (hp y hy.1).ne').mul
        (hs'.rpow_const_of_ne (p := η / 2) hs₀.ne')
    refine ⟨tube_log_restrict ?_ hm',tube_log_restrict ?_ (hb'.div hs' hs₀.ne'),
      tube_log_restrict EventuallyEq.rfl (hH.inv (hp y hy.1).ne')⟩
    · filter_upwards [hEq] with z hz
      simp only [m,tubeLogWeight,tubeLogSquare,hz]
    · filter_upwards [hEq] with z hz
      simp only [b,s,Pi.div_apply,tubeLogComponent,tubeLogSquare,hz]
  exact ⟨fun y hy => (h y hy).1,fun y hy => (h y hy).2.1,fun y hy => (h y hy).2.2⟩

end RemovableSingularityLean.OneSidedCurvature
