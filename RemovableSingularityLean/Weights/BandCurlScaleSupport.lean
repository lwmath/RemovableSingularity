/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleArea
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Support

/-!
# Relative compact support under dilation

§7. Extend the test by zero at the two edges of the
annulus. Relative compactness separates its support from both edges,
and the projected gradient of the extension vanishes on the remainder
of the physical counting domain.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ} {I : Set E3}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)

private theorem band_curl_scale_extend {U D : Set E3} {ψ : E3 → ℝ}
    (ho : IsOpen U) (hl : ∃ C, LipschitzOnWith C ψ (D ∩ U))
    (hk : HasCompactSupport ((D ∩ U).domRestrict ψ)) :
    ∃ C, LipschitzOnWith C (U.indicator ψ) D := by
  obtain ⟨L,hL⟩ := hl
  let K := (Subtype.val : (D ∩ U : Set E3) → E3) '' tsupport ((D ∩ U).domRestrict ψ)
  have hc : IsCompact K := hk.isCompact.image continuous_subtype_val
  have hs : K ⊆ D ∩ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  obtain ⟨d,hd,hU⟩ := hc.exists_thickening_subset_open ho (hs.trans inter_subset_right)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hL.continuousOn.mono hs)
  let C := max L (M/d).toNNReal
  have hC : M/d ≤ (C : ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hout (x) (hx : x ∈ D) (y) (hy : y ∉ U) :
      dist (U.indicator ψ x) (U.indicator ψ y) ≤ (C:ℝ) * dist x y := by
    rw [indicator_of_notMem hy,dist_zero_right]
    by_cases hz : U.indicator ψ x = 0
    · rw [hz,norm_zero]; exact mul_nonneg C.coe_nonneg dist_nonneg
    have hu : x ∈ U := Classical.byContradiction fun h => hz (indicator_of_notMem h _)
    rw [indicator_of_mem hu] at hz ⊢
    have hxK : x ∈ K := ⟨⟨x,hx,hu⟩,subset_tsupport _ hz,rfl⟩
    have he : d ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_gt fun h => hy (hU (mem_thickening_iff.mpr ⟨x,hxK,h⟩))
    exact (hM x hxK).trans (((div_le_iff₀ hd).mp hC).trans
      (mul_le_mul_of_nonneg_left he C.coe_nonneg))
  refine ⟨C,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hu : x ∈ U
  · by_cases hv : y ∈ U
    · rw [indicator_of_mem hu,indicator_of_mem hv]
      exact (hL.weaken (le_max_left L (M/d).toNNReal)).dist_le_mul x ⟨hx,hu⟩ y ⟨hy,hv⟩
    exact hout x hx y hv
  rw [dist_comm,dist_comm x y]
  exact hout y hy x hu

theorem band_curl_scale_support (hR : 0 < R) (hI : I ⊆ S)
    (hu : ∀ x ∈ I, ∀ᶠ z in 𝓝[S] x, z ∈ I) {ψ : E3 → ℝ} :
    let D := V ∩ X ⁻¹' I
    (∃ C, LipschitzOnWith C ψ D) → HasCompactSupport (D.domRestrict ψ) →
    ∃ v : E3 → ℝ, (∃ C, LipschitzOnWith C v I) ∧ HasCompactSupport (I.domRestrict v) ∧
      (∀ y ∈ V, v (R • y) = ψ y) ∧
      (∀ x ∈ I, x ∉ X '' D → v x = 0 ∧ gapBaseGradient S v x = 0) := by
  intro D hl hk
  let a : E3 →L[ℝ] E3 := R⁻¹ • ContinuousLinearMap.id ℝ E3
  let v := (Ω).indicator ψ ∘ a
  have hax (x) : R • a x = x := smul_inv_smul₀ hR.ne' _
  have hay (y) : a (R • y) = y := inv_smul_smul₀ hR.ne' _
  have ha (x) (hx : x ∈ I) : a x ∈ X ⁻¹' I := by
    change R • a x ∈ I
    rwa [hax]
  have he : D = (X ⁻¹' I) ∩ Ω := by
    ext y
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hI h.1,h.2⟩,h.1⟩⟩
  have ho : IsOpen Ω :=
    isOpen_Ioo.preimage continuous_norm
  obtain ⟨_,hL⟩ := band_curl_scale_extend (D := X ⁻¹' I) (ψ := ψ) ho
    (by rwa [← he]) (by rwa [← he])
  let K := (Subtype.val : D → E3) '' tsupport (D.domRestrict ψ)
  have hc : IsCompact (X '' K) :=
    (hk.isCompact.image continuous_subtype_val).image (continuous_id.const_smul R)
  have hs : X '' K ⊆ X '' D := image_mono (by rintro _ ⟨y,_,rfl⟩; exact y.property)
  have hsub : X '' D ⊆ I := image_subset_iff.mpr inter_subset_right
  have hm (x) (hx : x ∈ I) (hz : v x ≠ 0) : x ∈ X '' K := by
    change (Ω).indicator ψ (a x) ≠ 0 at hz
    have hw : a x ∈ Ω := Classical.byContradiction fun h => hz (indicator_of_notMem h _)
    rw [indicator_of_mem hw] at hz
    have hd : a x ∈ D := he.symm ▸ (show a x ∈ (X ⁻¹' I) ∩ Ω from ⟨ha x hx,hw⟩)
    exact ⟨a x,⟨⟨a x,hd⟩,subset_tsupport _ hz,rfl⟩,hax x⟩
  refine ⟨v,⟨_,hL.comp a.lipschitzWith.lipschitzOnWith (fun x hx => ha x hx)⟩,?_,?_,?_⟩
  · have hh : IsCompact ((Subtype.val : I → E3) ⁻¹' (X '' K)) := by
      rw [Subtype.isCompact_iff,Subtype.image_preimage_val,inter_eq_self_of_subset_right
        (hs.trans hsub)]
      exact hc
    exact HasCompactSupport.of_support_subset_isCompact hh fun x hx => hm x x.property hx
  · intro y hy
    simp only [v,Function.comp_apply,hay,indicator_of_mem hy.2]
  intro x hx hn
  have hz : v =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [hu _ hx,mem_nhdsWithin_of_mem_nhds
      (hc.isClosed.isOpen_compl.mem_nhds (show x ∉ X '' K from mt (@hs x) hn))] with z hz h
    exact Classical.byContradiction fun h' => h (hm z hz h')
  refine ⟨hz.self_of_nhdsWithin (hI hx),?_⟩
  simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,
    hz.fderivWithin_eq_of_mem (hI hx),fderivWithin_const_apply,map_zero,
    inner_zero_right,zero_smul,sub_zero]

end RemovableSingularityLean.Weights
