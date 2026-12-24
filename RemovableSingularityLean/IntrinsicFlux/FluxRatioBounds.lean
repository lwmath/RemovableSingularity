/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrameRatio
import RemovableSingularityLean.IntrinsicFlux.FluxScaleSmooth
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-!
# Uniform bounds on the logarithmic radius correction

§5. Positivity on the compact set of
frames gives a smooth logarithm near each frame. The position
rescaling has derivative of norm at most one.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "U" => ball (0 : E3) 1

variable {F : E3 → E3 → ℝ} {l : ℝ}

private theorem flux_ratio_smooth (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (p : Data) (hp : p ∈ fluxFrames) : ContDiffAt ℝ 1 (fluxFrameRatio F) p := by
  obtain ⟨hd,he,_⟩ := flux_frame_variations hl hf hell p hp
  have hx : p.1.1 ∈ U :=
    closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp.1.1.1.1
  have hn := mem_sphere_zero_iff_norm.mp hp.1.1.1.2
  have hg := hf _ hx _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hC : ContDiffAt ℝ 1 (fun z : Data => (joP F z.1,joH F z.1)) p :=
    (white_coefficients_smooth hg).comp p contDiffAt_fst
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun z : Data => z.2 i) p :=
    (contDiffAt_apply ℝ (fun _ : Fin 2 => E3) i _).comp p contDiffAt_snd
  have hc (i j) : ContDiffAt ℝ 1 (fun z => fluxFrameP F z i j) p :=
    (hC.fst.clm_apply (hv i)).clm_apply (hv j)
  have hdet : ContDiffAt ℝ 1 (fun z => (fluxFrameP F z).det) p := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hr := Real.sqrt_pos.mpr hd
  have hs := Real.sqrt_pos.mpr hr
  have h0 (z : Data) : fluxRotD (fluxFrameP F z) 0 = fluxFrameP F z 1 1 := by
    simp [fluxRotD,frameQuadratic]
  unfold fluxFrameRatio fluxLogRatio
  simp only [h0]
  exact (((hc 1 1).sqrt he.ne').div ((hdet.sqrt hd.ne').sqrt hr.ne') hs.ne').log
    (div_pos (Real.sqrt_pos.mpr he) hs).ne'

private theorem flux_ratio_scale {R : Data → ℝ} {p : Data} {c : E3} {τ : ℝ} (ht : |τ| ≤ 1)
    (hR : ContDiffAt ℝ 1 R (fluxScaleFrame c τ p)) :
    ContDiffAt ℝ 1 (R ∘ fluxScaleFrame c τ) p ∧
      ‖fderiv ℝ (R ∘ fluxScaleFrame c τ) p‖ ≤ ‖fderiv ℝ R (fluxScaleFrame c τ p)‖ := by
  let M : Data →L[ℝ] Data := (chartScaleLinear τ).prodMap (ContinuousLinearMap.id ℝ _)
  have hM : ‖M‖ ≤ 1 := by
    refine M.opNorm_le_bound zero_le_one fun v => ?_
    change ‖(chartScaleLinear τ v.1,v.2)‖ ≤ 1 * ‖v‖
    rw [one_mul,Prod.norm_def,Prod.norm_def]
    refine max_le_max ?_ le_rfl
    simp only [chartScaleLinear_apply,Prod.norm_def,norm_smul,Real.norm_eq_abs]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ht) le_rfl
  have he : fluxScaleFrame c τ = fun z => ((c,0),0) + M z := by
    funext z
    change (fluxScalePoint c τ z.1,z.2) = ((c,0),0) + (chartScaleLinear τ z.1,z.2)
    simp only [fluxScalePoint,chartScaleLinear_apply,Prod.mk_add_mk,zero_add]
  have hc : ContDiffAt ℝ 1 (fluxScaleFrame c τ) p := by
    rw [he]
    exact contDiffAt_const.add M.contDiff.contDiffAt
  have hd : HasFDerivAt (fluxScaleFrame c τ) M p := by
    rw [he]
    exact M.hasFDerivAt.const_add _
  refine ⟨hR.comp p hc,?_⟩
  rw [fderiv_comp _ (hR.differentiableAt one_ne_zero) hd.differentiableAt,hd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hM)

theorem flux_ratio_bounds (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let G := fun y : E3 => F (c + τ • y)
      ∀ p ∈ fluxFrames, ContDiffAt ℝ 1 (fluxFrameRatio G) p ∧
        |fluxFrameRatio G p| ≤ C ∧ ‖fderiv ℝ (fluxFrameRatio G) p‖ ≤ C := by
  have hs := flux_ratio_smooth hl hf hell
  have hc : ContinuousOn (fluxFrameRatio F) fluxFrames :=
    fun p hp => (hs p hp).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ (fluxFrameRatio F)) fluxFrames :=
    fun p hp => ((hs p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨A,hA⟩ := flux_frames_compact.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := flux_frames_compact.exists_bound_of_continuousOn hd
  refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro c τ h G p hp
  obtain ⟨ht,hK,_⟩ := flux_scale_patch h
  have hm : fluxScaleFrame c τ p ∈ fluxFrames :=
    ⟨⟨⟨⟨hK hp.1.1.1.1,hp.1.1.1.2⟩,hp.1.1.2⟩,hp.1.2⟩,hp.2⟩
  obtain ⟨hg,hg'⟩ := flux_ratio_scale ht (hs _ hm)
  exact ⟨hg,(hA _ hm).trans (le_max_of_le_right (le_max_left _ _)),
    hg'.trans ((hB _ hm).trans (le_max_of_le_right (le_max_right _ _)))⟩

end RemovableSingularityLean.IntrinsicFlux
