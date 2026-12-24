/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteBoundary
import RemovableSingularityLean.RemovalCriteria.WhiteLiftVelocity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Normal acceleration of a surface curve

§3. Differentiating tangency in a regular defining equation
controls the normal acceleration of a boundary trace by the curvature
of the surface and the squared speed of the trace.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

/-- The velocity is tangent, and the normal acceleration is bounded
without a unit-speed assumption or a global choice of normal. -/
theorem white_trace_acceleration {S : Set E3} {γ : ℝ → E3} (hs : embedded_surface S)
    (hc : ContDiff ℝ 2 γ) (hm : ∀ t, γ t ∈ S) (t : ℝ) :
    surfaceProjection hs (γ t) (deriv γ t) = deriv γ t ∧
    ‖deriv (deriv γ) t - surfaceProjection hs (γ t) (deriv (deriv γ) t)‖ ≤
      gapBaseCurvature S (γ t) * ‖deriv γ t‖ ^ 2 := by
  obtain ⟨f, hf⟩ := hs _ (hm t)
  have hd := hc.differentiable (by norm_num)
  have ht (s : ℝ) (hg : defines_surface_at 2 f S (γ s)) :
      fderiv ℝ f (γ s) (deriv γ s) = 0 := by
    have hz : f ∘ γ =ᶠ[𝓝 s] fun _ => 0 :=
      ((hd s).continuousAt.eventually hg.2.2).mono fun u hu => hu.mp (hm u)
    exact ((strict_surface_equation hg).1.hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)
  have hN := gap_local_normal_eventually hf
  obtain ⟨hν, hu, _, hker⟩ := hN.self_of_nhds
  obtain ⟨φ, hφ⟩ := normal_chart_of_equation (hm t) hf hu hker
  constructor
  · rw [hφ.project hs, real_inner_comm, (hker _).mp (ht t hf), zero_smul, sub_zero]
  have hz : (fun s => ⟪(gapLocalNormal f ∘ γ) s, deriv γ s⟫) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(hd t).continuousAt.eventually hN] with s h
    exact (h.2.2.2 _).mp (ht s h.2.2.1)
  have hν' := (hν.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
  have ha := (hν'.inner ℝ (hc.differentiable_deriv_two t).hasDerivAt).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)
  rw [Function.comp_apply] at ha
  rw [hφ.project hs, sub_sub_cancel, norm_smul, hu, mul_one, Real.norm_eq_abs,
    real_inner_comm, eq_neg_of_add_eq_zero_left ha, abs_neg, sq, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_normal_deriv_le_curvature hs (hm t) hf (ht t hf)) (norm_nonneg _))

end RemovableSingularityLean.RemovalCriteria