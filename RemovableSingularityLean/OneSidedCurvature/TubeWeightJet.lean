/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogLocal
import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Logarithmic derivative of the positive weight on a surface window

Use a local defining equation to differentiate the weight and its
regularized square. Both functions agree with the prescribed ones on
the surface near the point. The two tangential gradients in the
logarithmic derivative are orthogonal to the prescribed normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "B" => ball (0 : E3) 1

theorem tube_weight_jet {F : E3 → E3 → ℝ} {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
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
      (∀ y ∈ S, 0 < graphHeight e w y + τ) → ∀ (β η : ℝ), ∀ x ∈ S ∩ W,
      let h := graphHeight e w
      let H := h x + τ
      let s := tubeLogSquare F e w N τ
      let m := tubeLogWeight F e w N τ β η
      let b := η • ((2 * s x)⁻¹ • gapBaseGradient S s x) - (β / H) • gapBaseGradient S h x
      0 < m x ∧ gapBaseGradient S m x = m x • b ∧ ⟪N x,b⟫ = 0 := by
  obtain ⟨_,_,hlocal⟩ := tube_log_local hl hL hh hf hell
  intro S U W e w N τ ho hu he hw hd hm hs hsu hW hN hn hp β η x hx h H s m b
  obtain ⟨g,hg,hgN⟩ := tube_tilt_orient hs hW hN hn x hx
  obtain ⟨hs₀,_,_,hv,hA,hH,_⟩ := hlocal ho hu he hw hd hm hs hsu hx.1 hg (hp x hx.1)
  let s' := tubeLogSquare F e w (leafNormal g) τ
  let m' := tubeLogWeight F e w (leafNormal g) τ β η
  have heS : s =ᶠ[𝓝[S] x] s' := by
    filter_upwards [hgN] with y hy
    simp only [s,s',tubeLogSquare,hy]
  have heM : m =ᶠ[𝓝[S] x] m' := by
    filter_upwards [hgN] with y hy
    simp only [m,m',tubeLogWeight,tubeLogSquare,hy]
  have hc {u v : E3 → ℝ} (h : u =ᶠ[𝓝[S] x] v) :
      gapBaseGradient S u x = gapBaseGradient S v x := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,h.fderivWithin_eq_of_mem hx.1]
  refine ⟨?_,?_,?_⟩
  · rw [heM.self_of_nhdsWithin hx.1]
    exact mul_pos (Real.rpow_pos_of_pos (hp x hx.1) _) (Real.rpow_pos_of_pos hs₀ _)
  · have hj := (tube_log_jet hs hx.1 β η hs₀ (hp x hx.1) hv
      (hA.differentiableAt one_ne_zero) hH).2.2.1
    have hshift : gapBaseGradient S (fun y => h y + τ) x = gapBaseGradient S h x := by
      simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,fderivWithin_add_const]
    unfold b
    rw [hc heM,heM.self_of_nhdsWithin hx.1,hc heS,heS.self_of_nhdsWithin hx.1,
      smul_smul,← div_eq_mul_inv,← hshift]
    exact hj
  · have ht (u) : ⟪N x,gapBaseGradient S u x⟫ = 0 := by
      have hj : gapBaseGradient S u x = (svJet (S ∩ W) N u x).2 :=
        congrArg Prod.snd (higher_lip_jet hs hW hx (hn x hx) u)
      rw [hj]
      exact tube_proj_tangent (hn x hx).1 (gradientWithin u (S ∩ W) x)
    simp only [b,inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero]

end RemovableSingularityLean.OneSidedCurvature
