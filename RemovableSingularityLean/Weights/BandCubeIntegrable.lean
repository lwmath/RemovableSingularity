/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMassArea
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Ring

/-!
# Integrability of the three physical quantities

§6. Finiteness of the cutoff measure suffices for
integration at the current stage. No induction bound on its total
mass is used. Values outside the core carry zero weight.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real MeasureTheory LocalGeometry OneSidedCurvature

local notation "μ" => surfaceMeasure E3

theorem band_cube_integrable {S A : Set E3} {W P q E : E3 → ℝ} {Z H : E3 → E3}
    {B : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {c K C : ℝ}
    (hA : MeasurableSet A) (ha : A ⊆ S) (hK : 0 < K)
    (hd : ∀ x ∈ A, 0 ≤ relativeCurvatureRadius S x)
    (hd' : ContinuousOn (relativeCurvatureRadius S) A)
    (hw : ∀ x ∈ A, 0 ≤ W x * P x)
    (hq : ∀ x ∈ A, K⁻¹ ≤ q x ∧ q x ≤ K)
    (hW : ContinuousOn W A) (hP : ContinuousOn P A) (hQ : ContinuousOn q A)
    (hB : ContinuousOn B A) (hZ : ContinuousOn Z A) (hH : Measurable H) (hE : Measurable E)
    (hf : IsFiniteMeasure (bandCubeMass S A W P)) :
    let w := A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x)
    let r := fun x => 1 / (relativeCurvatureRadius S x)^2
    let X := fun x => B x (Z x) (Z x)
    let V := fun x => Z x - c • H x
    let O := fun x => B x (V x) (V x)
    let U := fun f : E3 → ℝ => fun x => (w x*q x)*f x
    (∀ x ∈ A, X x ∈ Icc 0 (C*r x) ∧ O x ∈ Icc 0 (C*r x) ∧ E x ∈ Icc 0 (C*r x)) →
    AEStronglyMeasurable (fun x => w x*r x) ((μ).restrict S) ∧
    AEStronglyMeasurable (U r) ((μ).restrict S) ∧
    IntegrableOn (U X) S μ ∧ IntegrableOn (U O) S μ ∧ IntegrableOn (U E) S μ := by
  classical
  intro w r X V O U hbound
  let ν := ((μ).restrict S).restrict A
  have hm : AEMeasurable (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x) ν :=
    (((measurable_norm.pow_const (-2:ℝ)).aemeasurable.mul
      (hP.aemeasurable hA)).mul (hW.aemeasurable hA))
  have hr : AEMeasurable r ν :=
    aemeasurable_const.div ((hd'.aemeasurable hA).pow_const 2)
  have hq' : AEMeasurable q ν := hQ.aemeasurable hA
  have hmeas (f : E3 → ℝ) (h : AEMeasurable f ν) :
      AEStronglyMeasurable (fun x => w x * f x) ((μ).restrict S) := by
    have heq : (fun x => w x * f x) =
        A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x * f x) := by
      funext x
      by_cases hx : x ∈ A
      · simp only [w,indicator_of_mem hx]
      simp only [w,indicator_of_notMem hx,zero_mul]
    rw [heq]
    exact ((aemeasurable_indicator_iff hA).mpr (hm.mul h)).aestronglyMeasurable
  have hu (f : E3 → ℝ) (h : AEMeasurable f ν) :
      AEStronglyMeasurable (U f) ((μ).restrict S) := by
    simpa only [U,mul_assoc] using hmeas (fun x => q x * f x) (hq'.mul h)
  have hint := (band_cube_mass_area hA ha hd hw hf (hmeas r hr)).1
  have hi (f : E3 → ℝ) (h : AEMeasurable f ν) (hb : ∀ x ∈ A, f x ∈ Icc 0 (C*r x)) :
      IntegrableOn (U f) S μ := by
    refine (hint.const_mul (K*C)).mono' (hu f h) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · have hq₀ := (inv_pos.mpr hK).le.trans (hq x hx).1
      have hw₀ : 0 ≤ w x := by
        unfold w
        rw [indicator_of_mem hx,mul_assoc,mul_comm (P x)]
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw x hx)
      have hh := hb x hx
      change ‖w x*q x*f x‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw₀ hq₀) hh.1),mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hq x hx).2 hh.2 hh.1 hK.le) hw₀).trans_eq
        (by ring)
    simp only [U,w,indicator_of_notMem hx,zero_mul,mul_zero,norm_zero,le_refl]
  have hx : AEMeasurable X ν := ((hB.clm_apply hZ).clm_apply hZ).aemeasurable hA
  have ho : AEMeasurable O ν := by
    let T := A ×ˢ (univ : Set E3)
    let L := fun p : E3 × E3 => B p.1 p.2 p.2
    have ht : MeasurableSet T := hA.prod MeasurableSet.univ
    have hl : ContinuousOn L T := by
      have hh := hB.comp (continuous_fst.continuousOn : ContinuousOn Prod.fst T)
        (fun _ hx => hx.1)
      exact (hh.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
    have hL : Measurable (T.indicator L) := by
      have he : T.indicator L = T.piecewise L (fun _ => 0) := by
        funext x
        by_cases hx : x ∈ T <;> simp [hx]
      rw [he]
      exact hl.measurable_piecewise continuousOn_const ht
    have hv : AEMeasurable V ν :=
      (hZ.aemeasurable hA).sub (hH.const_smul c).aemeasurable
    refine (hL.comp_aemeasurable (aemeasurable_id.prodMk hv)).congr ?_
    filter_upwards [ae_restrict_mem hA] with x hx'
    exact indicator_of_mem (show (x,V x) ∈ T from ⟨hx',mem_univ _⟩) L
  exact ⟨hmeas _ hr,hu _ hr,hi X hx (fun x h => (hbound x h).1),
    hi O ho (fun x h => (hbound x h).2.1),hi E hE.aemeasurable (fun x h => (hbound x h).2.2)⟩

end RemovableSingularityLean.Weights
