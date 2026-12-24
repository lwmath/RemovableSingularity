/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialRadiusAE
public import RemovableSingularityLean.Weights.InitialRadiusGradient
public import RemovableSingularityLean.Weights.InitialGradient
public import RemovableSingularityLean.Weights.BandRaise
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-!
# Differentiating the two factors of the band cutoff

§6 and §7. Use the same retraction to differentiate
both factors. This only uses a surface derivative of the relative
curvature radius, available almost everywhere.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter Metric MeasureTheory LocalGeometry OneSidedCurvature
open scoped ContDiff Topology RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_cut_product {S : Set E3} {a b : ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    let d := relativeCurvatureRadius S
    let χ := fun x => a (logRadius x) * b (d x)
    LocallyLipschitzOn S χ ∧ ∀ x ∈ S, DifferentiableWithinAt ℝ d S x →
      DifferentiableWithinAt ℝ χ S x ∧
      ‖x‖ • gapBaseGradient S χ x =
        a (logRadius x) • (deriv b (d x) • (‖x‖ • gapBaseGradient S d x)) +
        b (d x) • (deriv a (logRadius x) • (-bandR S x)) := by
  intro d χ
  have hc (x) (hx : x ∈ S) : ContDiffAt ℝ 1 logRadius x :=
    ((contDiffAt_norm ℝ (show x ≠ 0 from (hp.1 hx).2)).log
      (norm_ne_zero_iff.mpr (hp.1 hx).2)).neg
  constructor
  · intro x hx
    obtain ⟨K,U,hU,hk⟩ := (hc x hx).exists_lipschitzOnWith
    obtain ⟨L,V,hV,hl⟩ := (initial_radius_ae hs hp).1 hx
    let w := fun y => (logRadius y,d y)
    let f := fun z : ℝ × ℝ => a z.1 * b z.2
    have hf : ContDiff ℝ 1 f := (ha.comp contDiff_fst).mul (hb.comp contDiff_snd)
    obtain ⟨A,T,hT,ht⟩ := (hf.contDiffAt (x := w x)).exists_lipschitzOnWith
    have hw : LipschitzOnWith (max K L) w (U ∩ V) :=
      (hk.mono inter_subset_left).prodMk (hl.mono inter_subset_right)
    have hcont : ContinuousWithinAt w S x := (hc x hx).continuousAt.continuousWithinAt.prodMk_nhds
      (initial_radius_continuous hs hp x hx)
    exact ⟨_,(U ∩ V) ∩ w ⁻¹' T,inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU) hV)
      (hcont hT),ht.comp (hw.mono inter_subset_left) (fun _ hz => hz.2)⟩
  intro x hx hd
  have hx₀ : x ≠ 0 := (hp.1 hx).2
  obtain ⟨p,hpx,_,hm,he,hdp⟩ := band_retract hs hx (norm_pos_iff.mpr hx₀)
  let r := fun y : E3 => log ‖y‖
  have hr : DifferentiableAt ℝ r x :=
    ((contDiffAt_norm ℝ hx₀).differentiableAt one_ne_zero).log (norm_ne_zero_iff.mpr hx₀)
  have hP (U : E3 → ℝ) (hU : DifferentiableWithinAt ℝ U S x) :
      HasFDerivAt (fun z => U (p z)) (innerSL ℝ (gapBaseGradient S U x)) x := by
    have hh := band_pullback_proj hs hdp.differentiableAt hm (f := U)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rwa [hpx] at hh
  have ha' := (ha.differentiable one_ne_zero (logRadius x)).hasDerivAt
  have hb' := (hb.differentiable one_ne_zero (d x)).hasDerivAt
  have h₁ := ha'.comp_hasFDerivAt_of_eq x (hP r hr.differentiableWithinAt).neg
    (by change logRadius x = -r (p x);rw [hpx];rfl)
  have h₂ := hb'.comp_hasFDerivAt_of_eq x (hP d hd) (congrArg d hpx.symm)
  have h₃ := h₁.mul h₂
  refine ⟨h₃.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem
    (he.mono fun _ h => congrArg χ h.symm) hx,?_⟩
  have h₄ := (band_raise_surface (f := χ) hs hpx hm he hdp h₃).symm
  simp only [Function.comp_apply,Pi.neg_apply,hpx,map_add,map_smul,map_neg,band_raise_inner] at h₄
  exact h₄

end RemovableSingularityLean.Weights
