/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialRate
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise expansion of the corrected radial field

§7. Match the regular polar frame with a local
differentiable representative, then estimate the component along
the direction of the vector error. At critical points both fields
vanish. The resulting constant depends only on the integrand.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open NormedSpace
local notation "D" => fderiv ℝ

private theorem radial_error_component {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {M : ℝ} (hM : 0 < M)
    (hb : ∀ p ∈ fluxFrames, ContDiffAt ℝ 1 (fluxFrameRatio F) p ∧
      |fluxFrameRatio F p| ≤ M ∧ ‖D (fluxFrameRatio F) p‖ ≤ M)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {x w : E3} (hx : x ∈ S) (hx' : x ≠ 0) (hr : ‖x‖ < 1/8)
    (hp : 0 < radialSpeed N x) (hw : ‖w‖ = 1) (ht : ⟪N x,w⟫ = 0) :
    |⟪radialX F S N e x - radialLeading F N e x,w⟫| ≤
      4*M*((⟪x,N x⟫/‖x‖)^2 + ‖x‖*gapBaseCurvature S x + ‖x‖) := by
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  let G := fun y => radialSpeedSq n y * fluxFrameRatio F (radialChartData n y)
  let E := fluxOrientedFrame (N x) (e x)
  let P := frameHessian (F x) (N x) E
  have hn' : n x = N x := (hN.self_of_nhdsWithin hx).symm
  have ht' : ⟪n x,w⟫ = 0 := by rw [hn',ht]
  have hγ' : radialSpeed n x = radialSpeed N x := by simp only [radialSpeed,hn']
  have hr' : ‖svProj (n x) x‖ = ‖x‖ * radialSpeed n x := by
    rw [hn',hγ']
    exact (radial_chart_eq (n := N) (e := e) hx' (hn x hx).1
      (he x hx).1 (he x hx).2 (hγ x hx) hp).1
  have hz : svProj (n x) x ≠ 0 := by
    rw [← norm_pos_iff,hr',hγ']
    exact mul_pos (norm_pos_iff.mpr hx') hp
  have he' := radial_chart_local hx' hc hx hn he hγ hp hN
  have hE : (fun i => radialChart n i x) = E := he'.self_of_nhdsWithin hx
  have hG : radialG F N e =ᶠ[𝓝[S] x] G := by
    filter_upwards [self_mem_nhdsWithin,hN,he',
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx')] with y hy hyn hyE hy'
    change radialSpeed N y ^ 2 *
      fluxFrameRatio F ((y,N y),fluxOrientedFrame (N y) (e y)) =
        radialSpeedSq n y * fluxFrameRatio F (radialChartData n y)
    rw [(radial_speed_sq hy' (hn y hy).1).2]
    have hn'' : n y = N y := hyn.symm
    unfold radialSpeedSq radialChartData
    rw [hn'',hyE]
  have hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1 := (gap_local_normal_eventually hg).mono fun _ h => h.2.1
  have hd : DifferentiableAt ℝ n x :=
    (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  obtain ⟨hdG,hbound⟩ := radial_chart_derivative hL hf hell hM hb hx' hr hu hd hz hr' hw ht'
  have hgrad : ⟪gapBaseGradient S (radialG F N e) x,w⟫ = D G x w :=
    radial_gradient_apply hs hx hg ht'
      (hdG.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hG (hG.self_of_nhdsWithin hx))
  have hP : fluxFrameP F (radialChartData n x) = P := by
    unfold radialChartData
    rw [hn',hE]
    rfl
  have hR : ‖x‖⁻¹ • svProj (N x) x = radialSpeed N x • E 0 := by
    rw [radial_direction (hn x hx).1 (he x hx).2 (hγ x hx),
      smul_comm,inv_smul_smul₀ (norm_ne_zero_iff.mpr hx')]
    rfl
  rw [hγ',hP,show radialChart n 1 x = E 1 from congrFun hE 1,hn'] at hbound
  have heq : ⟪radialX F S N e x - radialLeading F N e x,w⟫ =
      ‖x‖ * D G x w + radialSpeed N x * (P 0 1/P 1 1) * ⟪w,E 1⟫ := by
    change ⟪‖x‖⁻¹ • svProj (N x) x + ‖x‖ • gapBaseGradient S (radialG F N e) x -
      radialSpeed N x • (E 0 - (P 0 1/P 1 1) • E 1),w⟫ = _
    rw [hR]
    simp only [inner_sub_left,inner_add_left,real_inner_smul_left,hgrad,real_inner_comm (E 1) w]
    ring
  rw [heq]
  have hk : ‖D n x w‖ ≤ gapBaseCurvature S x := flux_normal_bound hs hx hg ht' hw
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (norm_nonneg _))) le_rfl) (by positivity))

/-- The polar expansion, uniformly for all embedded surfaces and all
measurable or nonmeasurable choices of a polar frame at critical levels. -/
theorem radial_expansion {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ {S : Set E3} {N e : E3 → E3},
      embedded_surface S → (0 : E3) ∉ S → ContinuousOn N S →
      (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
      (∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0) →
      (∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x) →
      ∀ x ∈ S, ‖x‖ < 1/8 →
        ‖radialX F S N e x - radialLeading F N e x‖ ≤
          D₀ * ((⟪x,N x⟫/‖x‖)^2 + ‖x‖*gapBaseCurvature S x + ‖x‖) := by
  obtain ⟨M,hM,hb'⟩ := flux_ratio_bounds hL hf (fun y hy n hn => (hell y hy n hn).2.2)
  have hb : ∀ p ∈ fluxFrames, ContDiffAt ℝ 1 (fluxFrameRatio F) p ∧
      |fluxFrameRatio F p| ≤ M ∧ ‖D (fluxFrameRatio F) p‖ ≤ M := by
    simpa only [one_smul,zero_add] using hb' 0 1 (by norm_num)
  refine ⟨max 1 (4*M),le_max_left _ _,?_⟩
  intro S N e hs h₀ hc hn he hγ x hx hr
  have hx' : x ≠ 0 := fun h => h₀ (h ▸ hx)
  have hk := gapBaseCurvature_nonneg S x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (4*M)) (by positivity))
  rcases (show 0 ≤ radialSpeed N x from Real.sqrt_nonneg _).eq_or_lt with hz | hp
  · have hX := radial_X_critical (F := F) (fun p h => (hb p h).2.1) hs hc hn he
      hx hx' hr (hγ x hx) hz.symm
    have hu : radialLeading F N e x = 0 := by simp [radialLeading,← hz]
    rw [hX,hu,sub_zero,norm_zero]
    positivity
  let Z := radialX F S N e x - radialLeading F N e x
  change ‖Z‖ ≤ _
  by_cases hz : Z = 0
  · rw [hz,norm_zero]
    positivity
  have hw : ‖normalize Z‖ = 1 := norm_normalize hz
  have ht : ⟪N x,normalize Z⟫ = 0 := by
    obtain ⟨_,ho⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
    have ht' := radial_X_tangent F e hs hc hn hx
    simp only [NormedSpace.normalize,Z,radialLeading,inner_sub_right,real_inner_smul_right,
      ht',ho,mul_zero,sub_zero]
  have h := radial_error_component hL hf hell hM hb hs hc hn he hγ hx hx' hr hp hw ht
  have hi : ⟪Z,normalize Z⟫ = ‖Z‖ := by
    calc
      _ = ⟪‖Z‖ • normalize Z,normalize Z⟫ := by rw [norm_smul_normalize]
      _ = _ := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one]
  exact ((hi.symm.le).trans (le_abs_self _)).trans h

end RemovableSingularityLean.StableRemoval
