/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost of the transition region in the preceding moment

§6. On an arbitrary measurable piece of the new domain
where d ≤ H λ, charge the new inverse square integral to the old
moment at the full exponent. No new moment is used.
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

theorem band_rim_cost {S A U : Set E3} {V W : E3 → ℝ} {D H η L c : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hD : 0 ≤ D) (hH : 0 < H) (hη : 0 < η)
    (ha : A ⊆ S) (hm : MeasurableSet U) (hu : U ⊆ A)
    (hv : Measurable (A.indicator V))
    (h : ∀ x ∈ U, 0 ≤ V x ∧ V x ≤ D * exp (c*L) * W x ∧ 0 ≤ W x ∧
      relativeCurvatureRadius S x ≤ H * bandCutoff L) :
    let d := relativeCurvatureRadius S
    let g := fun x => W x * d x ^ (-(2+η))
    let f := fun x => V x * d x ^ (-2 : ℝ)
    IntegrableOn g U radialMeasure →
      IntegrableOn f U radialMeasure ∧
      (∫ x in U, f x ∂radialMeasure) ≤
        D * H ^ η * (exp (c*L) * bandCutoff L ^ η) * ∫ x in U, g x ∂radialMeasure := by
  intro d g f hi
  let B := D * H ^ η * (exp (c*L) * bandCutoff L ^ η)
  have hl : 0 < bandCutoff L := exp_pos _
  have hv' : AEMeasurable V (radialMeasure.restrict U) :=
    hv.aemeasurable.congr (by
      filter_upwards [ae_restrict_mem hm] with x hx
      exact indicator_of_mem (hu hx) _)
  have hd : AEMeasurable d (radialMeasure.restrict U) :=
    ((initial_radius_continuous hs hp).mono (hu.trans ha)).aemeasurable hm
  have hf : AEStronglyMeasurable f (radialMeasure.restrict U) :=
    (hv'.mul (hd.pow_const (-2 : ℝ))).aestronglyMeasurable
  have hb (x) (hx : x ∈ U) : 0 ≤ f x ∧ f x ≤ B * g x := by
    have hn := norm_pos_iff.mpr (hp.1 (ha (hu hx))).2
    have hdx : 0 < d x := div_pos (cappedRadius_pos hs (by positivity) (ha (hu hx))) hn
    obtain ⟨hvx,hvw,hw,hd'⟩ := h x hx
    refine ⟨mul_nonneg hvx (rpow_nonneg hdx.le _),?_⟩
    unfold f
    rw [show (-2:ℝ) = η + -(2+η) by ring, rpow_add hdx,← mul_assoc]
    have hpow := rpow_le_rpow hdx.le hd' hη.le
    rw [mul_rpow hH.le hl.le] at hpow
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hvw hpow (rpow_nonneg hdx.le _)
      (by positivity)) (rpow_nonneg hdx.le _)).trans_eq ?_
    unfold B g
    ring
  have hf' : IntegrableOn f U radialMeasure := by
    refine (hi.const_mul B).mono' hf ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  exact ⟨hf',(setIntegral_mono_on hf' (hi.const_mul B) hm
    (fun x hx => (hb x hx).2)).trans_eq (integral_const_mul _ _)⟩

end RemovableSingularityLean.Weights
