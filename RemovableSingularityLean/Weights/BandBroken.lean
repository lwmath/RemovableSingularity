/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPsiCutoff
public import RemovableSingularityLean.Weights.BandRimCost
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity

/-!
# The broken moment at the current cutoff

§6. Allow ψ to be evaluated at a comparable radius.
The loss depends on the comparison constants and the exponent,
while the scale factor vanishes by band_broken_limit.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_broken {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    {S A U : Set E3} {V W r : E3 → ℝ} {D H B η L L' c : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hD : 0 ≤ D) (hH : 0 < H) (hB : 0 < B) (hη : 0 < η)
    (ha : A ⊆ S) (hm : MeasurableSet U) (hu : U ⊆ A)
    (hv : Measurable (A.indicator V)) (hmr : AEMeasurable r (radialMeasure.restrict U))
    (h : ∀ x ∈ U, 0 ≤ V x ∧ V x ≤ D * exp (c*L) * W x ∧ 0 ≤ W x ∧
      0 < r x ∧ r x ≤ H * bandCutoff L ∧ relativeCurvatureRadius S x ≤ B * r x) :
    let d := relativeCurvatureRadius S
    let ψ := bandPsi φ η (bandCutoff L' / 1000)
    let g := fun x => W x * d x ^ (-(2+η))
    let f := fun x => V x * d x ^ (-2 : ℝ) * ψ (r x)
    IntegrableOn g U radialMeasure →
      IntegrableOn f U radialMeasure ∧
      (∫ x in U, f x ∂radialMeasure) ≤
        D * (B ^ η * exp 16 * (1000*H) ^ (η/2)) *
        (exp (c*L) * (bandCutoff L / bandCutoff L') ^ (η/2)) *
          ∫ x in U, g x ∂radialMeasure := by
  intro d ψ g f hi
  let G := D * (B ^ η * exp 16 * (1000*H) ^ (η/2)) *
    (exp (c*L) * (bandCutoff L / bandCutoff L') ^ (η/2))
  have hv' : AEMeasurable V (radialMeasure.restrict U) :=
    hv.aemeasurable.congr (by
      filter_upwards [ae_restrict_mem hm] with x hx
      exact indicator_of_mem (hu hx) _)
  have hd : AEMeasurable d (radialMeasure.restrict U) :=
    ((initial_radius_continuous hs hp).mono (hu.trans ha)).aemeasurable hm
  have hψ : Measurable ψ := by
    have hF := (band_primitive hc).1.continuous.measurable
    unfold ψ bandPsi
    exact ((measurable_const.sub (measurable_const.mul (measurable_id.log.sub
      measurable_const))).sub (measurable_const.mul
        (hF.comp (measurable_const.mul (measurable_id.log.sub measurable_const))))).exp
  have hf : AEStronglyMeasurable f (radialMeasure.restrict U) :=
    ((hv'.mul (hd.pow_const (-2 : ℝ))).mul (hψ.comp_aemeasurable hmr)).aestronglyMeasurable
  have hb (x) (hx : x ∈ U) : 0 ≤ f x ∧ f x ≤ G * g x := by
    have hn := norm_pos_iff.mpr (hp.1 (ha (hu hx))).2
    have hdx : 0 < d x := div_pos (cappedRadius_pos hs (by positivity) (ha (hu hx))) hn
    obtain ⟨hvx,hvw,hw,hrx,hu',hb⟩ := h x hx
    have hp' : 0 < ψ (r x) := exp_pos _
    refine ⟨mul_nonneg (mul_nonneg hvx (rpow_nonneg hdx.le _)) hp'.le,?_⟩
    have hgain := band_psi_comparable hc hmon hl hr hH hB hdx hrx hη L L' hu' hb
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul hvw hgain (mul_nonneg hp'.le (rpow_nonneg hdx.le _)) (by positivity))
      (rpow_nonneg hdx.le (-(2+η)))
    unfold f G g ψ
    rw [show (-2:ℝ) = η + -(2+η) by ring,rpow_add hdx]
    apply le_trans _ (he.trans_eq ?_)
    · exact le_of_eq (by ring)
    ring
  have hf' : IntegrableOn f U radialMeasure := by
    refine (hi.const_mul G).mono' hf ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  exact ⟨hf',(setIntegral_mono_on hf' (hi.const_mul G) hm
    (fun x hx => (hb x hx).2)).trans_eq (integral_const_mul _ _)⟩

end RemovableSingularityLean.Weights
