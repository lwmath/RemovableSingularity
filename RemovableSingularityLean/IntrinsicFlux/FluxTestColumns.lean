/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Derivatives of a surface test and normal along a parametrization

§5. Each column of the differential is tangent, so the
tangential gradient and shape control the corresponding derivatives.
Neither estimate requires the column to be nonzero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

theorem flux_test_columns {S : Set E3} {X : Q → E3} {q : Q} {ν : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hX : DifferentiableAt ℝ X q) (hm : ∀ᶠ z in 𝓝 q, X z ∈ S)
    (hν : ContinuousWithinAt ν S (X q) ∧ ∀ᶠ y in 𝓝[S] (X q), euclideanUnitNormal S y (ν y))
    (hf : DifferentiableWithinAt ℝ f S (X q)) :
    DifferentiableAt ℝ (f ∘ X) q ∧ ∀ w : Q,
      |D (f ∘ X) q w| ≤ ‖gapBaseGradient S f (X q)‖ * ‖D X q w‖ ∧
      ‖D (ν ∘ X) q w‖ ≤ gapBaseCurvature S (X q) * ‖D X q w‖ := by
  have hdf := hf.hasFDerivWithinAt.comp_hasFDerivAt q hX.hasFDerivAt hm
  refine ⟨hdf.differentiableAt, ?_⟩
  intro w
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hm.self_of_nhds hν.1 hν.2
  obtain ⟨hc,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have ht : ⟪gapLocalNormal g (X q), D X q w⟫ = 0 := by
    apply (ho _).mp
    have hz : g ∘ X =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      (hm.and (hX.continuousAt.eventually hg.2.2)).mono fun _ h => h.2.mp h.1
    have hg' : ContDiffAt ℝ 2 g (X q) := hg.1.contDiffAt
    have hd := (hg'.differentiableAt (by decide)).hasFDerivAt.comp q hX.hasFDerivAt
    have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q).congr_of_eventuallyEq hz
    exact DFunLike.congr_fun (hd.unique hzero) w
  have hshape := tube_local_shape hs hm.self_of_nhds hg
  constructor
  · have hb : ⟪normalize (gapBaseNormal S (X q) (X q)), D X q w⟫ = 0 := by
      rcases hshape with ⟨h,_⟩ | ⟨h,_⟩ <;>
        simp only [h, normalize_neg, normalize_eq_self_of_norm_eq_one hn, inner_neg_left, ht,
          neg_zero]
    have hid : ⟪gapBaseGradient S f (X q), D X q w⟫ = D (f ∘ X) q w := by
      rw [gapBaseGradient, gapTangentialGradient, inner_sub_left, real_inner_smul_left, hb,
        mul_zero, sub_zero, inner_gradientWithin_left, hdf.fderiv]
      rfl
    rw [← hid]
    exact abs_real_inner_le_norm _ _
  have hx : Tendsto X (𝓝 q) (𝓝[S] (X q)) := tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt,hm⟩
  have hdn := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp q hX.hasFDerivAt
  have hxν : ν ∘ X =ᶠ[𝓝 q] gapLocalNormal g ∘ X := hx.eventually he
  rw [(hdn.congr_of_eventuallyEq hxν).fderiv, ContinuousLinearMap.comp_apply]
  let n := gapLocalNormal g (X q)
  have hp : (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ n).smulRight n) (D X q w) = D X q w := by
    change D X q w - ⟪gapLocalNormal g (X q), D X q w⟫ • n = D X q w
    rw [ht, zero_smul, sub_zero]
  have h := norm_gapTangentialShape_le S (gapBaseNormal S (X q)) (X q) (D X q w)
  rcases hshape with ⟨_,hs'⟩ | ⟨_,hs'⟩
  · rw [hs', ContinuousLinearMap.comp_apply, hp] at h
    exact h
  rw [hs', neg_apply, norm_neg, ContinuousLinearMap.comp_apply, hp] at h
  exact h

end RemovableSingularityLean.IntrinsicFlux
