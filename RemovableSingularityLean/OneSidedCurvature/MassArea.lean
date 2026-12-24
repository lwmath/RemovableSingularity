/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
public import RemovableSingularityLean.LocalGeometry.PolarSurface
public import RemovableSingularityLean.LocalGeometry.LogGapArea
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted area on the regular part of a minimizing fan

§4. Pass from the normalized surface measure to the product
of length and angle. The same constant multiplies both sides of the
mass estimate. Only C¹ regularity on a σ-compact polar domain is used.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem mass_param_area {X : Plane → E3} {s : Set Plane}
    (hσ : IsSigmaCompact s) (hin : InjOn X s) (hc : ∀ x ∈ s, ContDiffAt ℝ 1 X x)
    (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ X x)) (g : E3 → ℝ≥0∞) :
    (∫⁻ y in X '' s, g y ∂surfaceMeasure E3) =
      ∫⁻ x in s, g (X x) * ENNReal.ofReal (gapJac X x) ∂surfaceMeasure Plane := by
  have hs : MeasurableSet s := by
    obtain ⟨K,hK,hKs⟩ := hσ
    rw [← hKs]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hX : ContinuousOn X s := fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have hmap : Measure.map X ((gapParamArea X).restrict s) =
      (surfaceMeasure E3).restrict (X '' s) := by
    let : SigmaCompactSpace s := isSigmaCompact_iff_sigmaCompactSpace.mp hσ
    let K := fun n => ((↑) : s → Plane) '' compactCovering s n
    have hk (n) : IsCompact (K n) := (isCompact_compactCovering s n).image continuous_subtype_val
    have hm : Monotone K := fun _ _ h => image_mono (compactCovering_subset s h)
    have hcov : ⋃ n, K n = s := by
      unfold K
      rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
    have hsub (n) : K n ⊆ s := Subtype.coe_image_subset s _
    ext U hU
    have hm₁ : Monotone fun n => X ⁻¹' U ∩ K n := fun _ _ h => inter_subset_inter_right _ (hm h)
    have hm₂ : Monotone fun n => U ∩ X '' K n := fun _ _ h =>
      inter_subset_inter_right _ (image_mono (hm h))
    rw [Measure.map_apply_of_aemeasurable (hX.aemeasurable hs) hU,
      Measure.restrict_apply' hs, Measure.restrict_apply hU,
      ← hcov, image_iUnion, inter_iUnion, inter_iUnion, hm₁.measure_iUnion, hm₂.measure_iUnion]
    refine iSup_congr fun n => ?_
    have hKn := (hk n).measurableSet
    rw [← Measure.restrict_apply' hKn,
      ← Measure.map_apply_of_aemeasurable ((hX.mono (hsub n)).aemeasurable hKn) hU,
      gap_map_paramArea (hk n) (hin.mono (hsub n)) (fun x hx => hc x (hsub n hx))
        (fun x hx => hi x (hsub n hx)), Measure.restrict_apply hU]
  have hsub : Measure.map (s.domRestrict X) (Measure.comap ((↑) : s → Plane) (gapParamArea X)) =
      (surfaceMeasure E3).restrict (X '' s) := by
    rw [← hmap, ← map_comap_subtype_coe hs,
      AEMeasurable.map_map_of_aemeasurable _ measurable_subtype_coe.aemeasurable]
    · rfl
    · rw [map_comap_subtype_coe hs]
      exact hX.aemeasurable hs
  have hj : ContinuousOn (gapJac X) s := fun x hx =>
    (continuousAt_gap_normDet (hc x hx)).continuousWithinAt
  rw [← hsub, (hX.measurableEmbedding hs hin).lintegral_map]
  change (∫⁻ x : s, (g ∘ X) x ∂(gapParamArea X).comap (↑)) = _
  rw [lintegral_subtype_comap hs (g ∘ X), gapParamArea,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
      (hj.aemeasurable hs).ennreal_ofReal _ hs
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact lintegral_congr (fun _ => mul_comm _ _)

attribute [local instance] sv_plane_haar

/-- A regular polar parametrization. The radial, orthogonality
and angular equations determine the area density on the whole domain. -/
theorem mass_area {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ}
    (ho : IsSigmaCompact J) (hi : InjOn P J) (hc : ∀ q ∈ J, ContDiffAt ℝ 1 P q)
    (hj : ∀ q ∈ J, 0 < j q)
    (hg : ∀ q ∈ J, let L := fderiv ℝ P q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
        ⟪L (0,1), L (0,1)⟫ = j q ^ 2)
    (g : E3 → ℝ≥0∞) :
    (∫⁻ y in P '' J, g y ∂surfaceMeasure E3) =
      ENNReal.ofReal svAreaFactor * ∫⁻ q in J, g (P q) * ENNReal.ofReal (j q) := by
  let e : Plane ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let X := P ∘ e
  let s := e ⁻¹' J
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have he₀ : e (b 0) = (1,0) := by
    change ((b 0) 0, (b 0) 1) = _
    simp
  have he₁ : e (b 1) = (0,1) := by
    change ((b 1) 0, (b 1) 1) = _
    simp
  have hX (x) (hx : x ∈ s) : ContDiffAt ℝ 1 X x :=
    (hc (e x) hx).comp x e.contDiff.contDiffAt
  have hJac (x) (hx : x ∈ s) : gapJac X x = j (e x) := by
    obtain ⟨hr,hor,ha⟩ := hg (e x) hx
    have hd := ((hc (e x) hx).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (e.hasFDerivAt)
    have h := normDet_polar_columns (L := fderiv ℝ X x) (j := j (e x))
    rw [show fderiv ℝ X x = _ from hd.fderiv] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he₀, he₁] at h
    rw [gapJac,show fderiv ℝ X x = _ from hd.fderiv]
    exact (h hr hor ha).trans (abs_of_pos (hj _ hx))
  have hreg (x) (hx : x ∈ s) : Function.Injective (fderiv ℝ X x) := by
    change Function.Injective (fderiv ℝ X x).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    exact (hj _ hx).ne' ((hJac x hx).symm.trans (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h))
  have hin : InjOn X s := fun _ ha _ hb h => e.injective (hi ha hb h)
  have heq : X '' s = P '' J := by
    rw [show X = P ∘ e from rfl, image_comp, show s = _ from rfl,
      image_preimage_eq _ e.surjective]
  have hσ : IsSigmaCompact s := e.toHomeomorph.isEmbedding.isSigmaCompact_iff.mpr (by
    change IsSigmaCompact (e '' (e ⁻¹' J))
    rw [image_preimage_eq _ e.surjective]
    exact ho)
  have hs : MeasurableSet s := by
    obtain ⟨K,hK,heq⟩ := hσ
    rw [← heq]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  rw [← heq, mass_param_area hσ hin hX hreg,
    Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume, Measure.restrict_smul,
    lintegral_smul_measure, svAreaFactor, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def,
    ← he.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun q => g (P q) * ENNReal.ofReal (j q)) J]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [hJac x hx]
  rfl

end RemovableSingularityLean.OneSidedCurvature
