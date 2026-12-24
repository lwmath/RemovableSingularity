/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic.Ring

/-!
# Jacobian cancellation at Lipschitz regularity

§7. The localization of s f Y across interfaces is only
Lipschitz. As in the interior graph estimate, transfer a first
difference quotient before taking the limit. Use integrability
of the other factor in place of its continuity.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {f g : Plane → ℝ} {C K : ℝ≥0}

theorem band_moment_derivative_lp (hf : LipschitzWith C f) (hc : HasCompactSupport f)
    (u : Plane) :
    Integrable (fun x => D f x u) volume ∧ MemLp (fun x => D f x u) ∞ volume := by
  have he : (fun x => lineDeriv ℝ f x u) =ᵐ[volume] fun x => D f x u :=
    hf.ae_differentiableAt.mono fun _ hx => hx.lineDeriv_eq_fderiv
  have hl := (hf.memLp_lineDeriv u).ae_eq he
  refine ⟨?_,hl⟩
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    ((hl.locallyIntegrable le_top).integrableOn_isCompact (hc.fderiv_apply ℝ u))

private theorem band_moment_shift (hf : LipschitzWith C f) (hg : LipschitzWith K g)
    (hg' : HasCompactSupport g) (u v : Plane) :
    (∫ x, f (x + u) * D g x v) = -(∫ x, g (x - u) * D f x v) := by
  have hlip : LipschitzWith 1 (fun y : Plane => y + u) :=
    Isometry.lipschitzWith (isometry_add_right u)
  have hc := hf.comp hlip
  have h := hc.integral_lineDeriv_mul_eq (μ := volume) hg hg' (-v)
  change (∫ x, lineDeriv ℝ (fun y => f (y + u)) x (-v) * g x) =
    (∫ x, lineDeriv ℝ g x (- -v) * f (x + u)) at h
  rw [← integral_add_right_eq_self (fun x => g (x - u) * D f x v) u,← integral_neg]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hg.ae_differentiableAt] with x hx
    rw [neg_neg,hx.lineDeriv_eq_fderiv,mul_comm]
  refine integral_congr_ae ?_
  filter_upwards [hc.ae_differentiableAt] with x hx
  change DifferentiableAt ℝ (fun y => f (y + u)) x at hx
  rw [hx.lineDeriv_eq_fderiv,fderiv_comp_add_right,map_neg,neg_mul,add_sub_cancel_right,mul_comm]

theorem band_moment_jacobian (hf : LipschitzWith C f) (hg : LipschitzWith K g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (u v : Plane) :
    (∫ x, D f x u * D g x v - D f x v * D g x u) = 0 := by
  obtain ⟨hfv,hfv'⟩ := band_moment_derivative_lp hf hf' v
  obtain ⟨hgv,hgv'⟩ := band_moment_derivative_lp hg hg' v
  have hi : ∀ a : Plane, Integrable (fun x => f (x + a) * D g x v) volume := fun a =>
    ((measurePreserving_add_right volume a).integrable_comp_of_integrable
      (hf.continuous.integrable_of_hasCompactSupport hf')).mul_of_top_left hgv'
  have hj : ∀ a : Plane, Integrable (fun x => g (x + a) * D f x v) volume := fun a =>
    ((measurePreserving_add_right volume a).integrable_comp_of_integrable
      (hg.continuous.integrable_of_hasCompactSupport hg')).mul_of_top_left hfv'
  have h₁ := hf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hgv u
  have h₂ := hg.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hfv (-u)
  have he (t : ℝ) :
      (∫ x, (t⁻¹ • (f (x + t • u) - f x)) * D g x v) =
        -(∫ x, (t⁻¹ • (g (x + t • -u) - g x)) * D f x v) := by
    have hi0 := hi 0
    have hj0 := hj 0
    have h0 := band_moment_shift hf hg hg' 0 v
    simp only [add_zero,sub_zero] at hi0 hj0 h0
    simp only [smul_eq_mul,mul_assoc,sub_mul,integral_const_mul]
    rw [integral_sub (hi _) hi0,integral_sub (hj _) hj0,h0,
      band_moment_shift hf hg hg' _ v,smul_neg]
    simp only [sub_eq_add_neg,neg_neg]
    ring
  simp_rw [he] at h₁
  have h := tendsto_nhds_unique h₁ h₂.neg
  rw [integral_sub,sub_eq_zero]
  · refine Eq.trans ?_ (h.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [hf.ae_differentiableAt] with x hx
      rw [hx.lineDeriv_eq_fderiv]
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hg.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv,map_neg,neg_mul,neg_neg,mul_comm]
  · exact (band_moment_derivative_lp hf hf' u).1.mul_of_top_left hgv'
  exact hfv.mul_of_top_left (band_moment_derivative_lp hg hg' u).2

end RemovableSingularityLean.Weights
