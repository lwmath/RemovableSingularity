/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cost of the normal in the cancellation integral

§7. The chosen continuous normal agrees locally with the
normal of a defining equation. Test its coordinate derivative in
the direction of its surface gradient and apply the curvature bound
on the selected ball of radius one quarter of the flux radius.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped RealInnerProductSpace ContDiff

theorem band_curl_normal_cost {S V K P : Set E3} {H d k : ℝ} {ν : E3 → E3}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hc : ContinuousOn ν S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hsel : FluxTurnSelection S V K H d k P A T) (i : Fin 3) :
    LocallyLipschitzOn S (fun z => ν z i) ∧ ∀ x ∈ S ∩ V,
      fluxRadius S P d k x * ‖gapBaseGradient S (fun z => ν z i) x‖ ≤ 4 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let b := innerSL ℝ (e i)
  have he (v : E3) : b v = v i := by
    change ⟪e i,v⟫ = _
    rw [← e.repr_apply_apply,EuclideanSpace.basisFun_repr]
  have hloc (x) (hx : x ∈ S) : ∃ g : E3 → ℝ, defines_surface_at 2 g S x ∧
      (fun z => ν z i) =ᶠ[𝓝[S] x] b ∘ gapLocalNormal g ∧
      ContDiffAt ℝ 1 (b ∘ gapLocalNormal g) x := by
    obtain ⟨g,hg,hν⟩ := flux_normal_chart hs hx (hc x hx)
      ((eventually_mem_nhdsWithin).mono hn)
    refine ⟨g,hg,?_,b.contDiff.contDiffAt.comp x
      (gap_local_normal_eventually hg).self_of_nhds.1⟩
    filter_upwards [hν] with z hz
    rw [Function.comp_apply,he,hz]
  constructor
  · intro x hx
    obtain ⟨g,_,hν,hg⟩ := hloc x hx
    obtain ⟨C,B,hB,hC⟩ := hg.exists_lipschitzOnWith
    refine ⟨C,B ∩ {z | ν z i = b (gapLocalNormal g z)},
      inter_mem (mem_nhdsWithin_of_mem_nhds hB) hν,?_⟩
    intro y hy z hz
    dsimp only
    rw [show ν y i = _ from hy.2,show ν z i = _ from hz.2]
    exact hC hy.1 hz.1
  intro x hx
  obtain ⟨g,hg,hν,hu⟩ := hloc x hx.1
  let u := b ∘ gapLocalNormal g
  let v := gapBaseGradient S u x
  have hv : gapBaseGradient S (fun z => ν z i) x = v := by
    simp only [v,u,gapBaseGradient,gapTangentialGradient,gradientWithin,
      hν.fderivWithin_eq_of_mem hx.1]
  rw [hv]
  by_cases hzero : v = 0
  · simp [hzero]
  let w := NormedSpace.normalize v
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hzero
  have hN := (gap_local_normal_eventually hg).self_of_nhds
  have hproj := higher_gradient_local hs hx.1 hg (hu.differentiableAt one_ne_zero)
  have htan : ⟪gapLocalNormal g x,w⟫ = 0 := by
    have ht : ⟪gapLocalNormal g x,v⟫ = 0 := by
      unfold v u
      rw [hproj]
      exact tube_proj_tangent hN.2.1 _
    rw [show w = ‖v‖⁻¹ • v from rfl,real_inner_smul_right,ht,mul_zero]
  have hD := b.hasFDerivAt.comp x (hN.1.differentiableAt one_ne_zero).hasFDerivAt
  have hbound : ‖v‖ ≤ gapBaseCurvature S x := by
    calc
      ‖v‖ = ⟪‖v‖ • w,w⟫ := by
        rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one]
      _ = ⟪v,w⟫ := by rw [show ‖v‖ • w = v from NormedSpace.norm_smul_normalize v]
      _ = ⟪e i,fderiv ℝ (gapLocalNormal g) x w⟫ := by
        unfold v u
        rw [hproj,inner_sub_left,real_inner_smul_left,htan,mul_zero,sub_zero,
          inner_gradient_left,hD.fderiv]
        rfl
      _ ≤ ‖e i‖ * ‖fderiv ℝ (gapLocalNormal g) x w‖ := real_inner_le_norm _ _
      _ ≤ gapBaseCurvature S x := by
        rw [e.norm_eq_one,one_mul]
        exact flux_normal_bound hs hx.1 hg htan hw
  obtain ⟨_,_,_,_,_,_,_,_,_,hscale,_⟩ := hsel
  obtain ⟨hp,_,_,_,_,hb,_⟩ := (hscale (1/4) (by constructor <;> norm_num)).2 x hx
  have h := hb x hx.1 ((intrinsicEDist_self hx.1).trans_le bot_le)
  change 0 < 1 / 4 * fluxRadius S P d k x at hp
  change 1 / 4 * fluxRadius S P d k x * gapBaseCurvature S x ≤ 1 at h
  linarith only [h,mul_le_mul_of_nonneg_left hbound hp.le]

end RemovableSingularityLean.Weights
