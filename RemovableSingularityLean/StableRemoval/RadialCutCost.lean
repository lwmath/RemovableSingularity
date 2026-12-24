/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastRegular
public import RemovableSingularityLean.StableRemoval.RadialCutoff
public import RemovableSingularityLean.StableRemoval.FullTurnLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of discarding the two ends and the thin strip

§7. The weight need only be measurable on the current
core. Its values elsewhere are multiplied by a vanishing relative
gradient. The two remaining integrals use radial area.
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
local notation "Jet" => E3 × (ℝ × E3)


theorem radial_cut_regions {S : Set E3} {M : ℝ} {j : ℕ} {δ : ℕ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) :
    let V := countCore S M δ j
    MeasurableSet {x ∈ V | M/4 ≤ |logRadius x-M|} ∧
    MeasurableSet {x ∈ V | relativeCurvatureRadius S x ≤ 2*bandCutoff (δ j*M)} := by
  intro V
  have hV := count_core_measurable hs hp M δ j
  have hr : Measurable logRadius := measurable_norm.log.neg
  have hd : Measurable (fun z : S => relativeCurvatureRadius S z) :=
    (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
  have h : {x ∈ V | relativeCurvatureRadius S x ≤ 2*bandCutoff (δ j*M)} =
      V ∩ ((↑) : S → E3) '' {z : S | relativeCurvatureRadius S z ≤ 2*bandCutoff (δ j*M)} := by
    ext x
    exact ⟨fun hx => ⟨hx.1,⟨x,hx.1.1.1⟩,hx.2,rfl⟩,
      by rintro ⟨hx,z,hz,rfl⟩; exact ⟨hx,hz⟩⟩
  rw [h]
  exact ⟨hV.inter (measurableSet_le measurable_const (continuous_abs.measurable.comp (hr.sub_const M))),
    hV.inter ((measurableSet_gap_surface hs).subtype_image
      (measurableSet_le hd measurable_const))⟩

theorem radial_cut_cost {S : Set E3} {M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {W χ : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hM : 0 < M)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hm : (∫ x in countCore S M δ j, W x ∂μ) = 1)
    (hχ : LocallyLipschitzOn S χ)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → χ =ᶠ[𝓝[S] x] fun _ => 0) :
    let V := countCore S M δ j
    let d := relativeCurvatureRadius S
    let E := {x ∈ V | M/4 ≤ |logRadius x-M|}
    let T := {x ∈ V | d x ≤ 2*bandCutoff (δ j*M)}
    let G := fun x => ‖x‖^2 * ‖gapBaseGradient S χ x‖^2
    let u := fun x => W x * G x
    IntegrableOn (fun x => W x * d x^(-2:ℝ)) T μ →
    (∀ᵐ x ∂(μ).restrict V, G x ≤
      1024 * (E.indicator (fun _ => 1) x + T.indicator (fun y => d y^(-2:ℝ)) x)) →
    (∀ x ∈ S, 0 ≤ u x) ∧ IntegrableOn u S μ ∧
    (∫ x in S, u x ∂μ) ≤ 1024 * ((∫ x in E, W x ∂μ) + (∫ x in T, W x*d x^(-2:ℝ) ∂μ)) := by
  intro V d E T G u hiT hbound
  have hS := measurableSet_gap_surface hs
  have hV := count_core_measurable hs hp M δ j
  have hsub : V ⊆ S := fun _ h => h.1.1
  have hEV : E ⊆ V := fun _ h => h.1
  have hTV : T ⊆ V := fun _ h => h.1
  obtain ⟨hE,hT⟩ := radial_cut_regions (M := M) (j := j) (δ := δ) hs hp
  have hiW : IntegrableOn W V μ := by
    by_contra h
    exact one_ne_zero (hm.symm.trans (integral_undef h))
  have hW (x) (hx : x ∈ V) := hw x (count_core_subset S M δ j hx)
  obtain ⟨hl,hk,_⟩ := radial_band_test (δ := δ) (j := j) hp hM hχ
    (fun x hx h => (hz x hx h).self_of_nhdsWithin hx)
  obtain ⟨_,_,hlim⟩ := full_turn_lip_approx hs (isOpen_ball.sdiff isClosed_singleton)
    hp.1 (fun h => h.2 rfl) hl hk
  have hiG : IntegrableOn G S μ :=
    (hlim (fun q : Jet => ‖q.1‖^2 * ‖q.2.2‖^2)
      ((continuousOn_fst.norm.pow 2).mul (continuousOn_snd.snd.norm.pow 2))
      (by intro x _; simp)).2.1
  have hz' (x) (hx : x ∈ S) (hv : x ∉ V) : u x = 0 := by
    have hg : gapBaseGradient S χ x = 0 := by
      simp [gapBaseGradient,gapTangentialGradient,gradientWithin,
        (hz x hx hv).fderivWithin_eq_of_mem hx]
    simp [u,G,hg]
  have hnn (x) (hx : x ∈ S) : 0 ≤ u x := by
    by_cases h : x ∈ V
    · exact mul_nonneg (hW x h).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (hz' x hx h).ge
  let a := E.indicator W
  let b := T.indicator (fun x => W x * d x^(-2:ℝ))
  have hia : IntegrableOn a V μ := ((hiW.mono_set hEV).integrable_indicator hE).integrableOn
  have hib : IntegrableOn b V μ := (hiT.integrable_indicator hT).integrableOn
  have hub : ∀ᵐ x ∂(μ).restrict V, u x ≤ 1024 * (a x + b x) := by
    filter_upwards [ae_restrict_mem hV,hbound] with x hx h
    refine (mul_le_mul_of_nonneg_left h (hW x hx).le).trans_eq ?_
    unfold a b
    by_cases he : x ∈ E <;> by_cases ht : x ∈ T <;> simp [he,ht] <;> ring
  have hif := (hia.add hib).const_mul 1024
  have hiu : IntegrableOn u V μ := by
    refine hif.mono' (hiW.aestronglyMeasurable.mul (hiG.mono_set hsub).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hV,hub] with x hx h
    rwa [Real.norm_of_nonneg (hnn _ (hsub hx))]
  refine ⟨hnn,?_,?_⟩
  · refine (hiu.integrable_indicator hV).integrableOn.congr_fun ?_ hS
    intro x hx
    by_cases h : x ∈ V
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h,hz' x hx h]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub
    (fun x hx => hz' x hx.1 hx.2)]
  have h := integral_mono_ae hiu hif hub
  rw [integral_const_mul,integral_add' hia hib] at h
  unfold a b at h
  rwa [setIntegral_indicator hE,setIntegral_indicator hT,inter_eq_right.mpr hEV,
    inter_eq_right.mpr hTV] at h

end RemovableSingularityLean.StableRemoval
