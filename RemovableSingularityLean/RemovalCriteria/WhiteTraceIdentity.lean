/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Second derivative of a trace in a graph chart

§3. In a fixed chart containing a local segment of the boundary
trace, the height acceleration is the Hessian on the projected velocity
plus the graph differential on the projected acceleration.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem trace_velocity_eq {γ : ℝ → E3} {v : Plane → ℝ} {Q : E3 →L[ℝ] Plane}
    {m : E3} {t : ℝ} (hc : ContDiff ℝ 2 γ) (hv : ContDiffAt ℝ 2 v (Q (γ t)))
    (he : ∀ᶠ s in 𝓝 t, ⟪m, γ s⟫ = v (Q (γ s))) :
    (innerSL ℝ m) ∘ deriv γ =ᶠ[𝓝 t] fun s => fderiv ℝ v (Q (γ s)) (Q (deriv γ s)) := by
  have hd := hc.differentiable (by norm_num)
  have hgraph : (innerSL ℝ m) ∘ γ =ᶠ[𝓝 t] v ∘ (Q ∘ γ) := he
  have hcont : ContinuousAt (Q ∘ γ) t := Q.continuous.continuousAt.comp (hd t).continuousAt
  have hv' : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 v ((Q ∘ γ) s) :=
    hcont.eventually (hv.eventually (by norm_num))
  filter_upwards [hgraph.deriv, hv'] with s hs hvs
  have hl := (innerSL ℝ m).hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt
  have hQ := Q.hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt
  have hr := (hvs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hQ
  exact hl.deriv.symm.trans (hs.trans hr.deriv)

/-- The graph equation need only hold near the parameter in question. -/
theorem white_trace_identity {γ : ℝ → E3} {v : Plane → ℝ} {Q : E3 →L[ℝ] Plane}
    {m : E3} {t : ℝ} (hc : ContDiff ℝ 2 γ) (hv : ContDiffAt ℝ 2 v (Q (γ t)))
    (he : ∀ᶠ s in 𝓝 t, ⟪m, γ s⟫ = v (Q (γ s))) :
    ⟪m, deriv (deriv γ) t⟫ =
      fderiv ℝ (fderiv ℝ v) (Q (γ t)) (Q (deriv γ t)) (Q (deriv γ t)) +
      fderiv ℝ v (Q (γ t)) (Q (deriv (deriv γ) t)) := by
  have hQ := Q.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by norm_num) t).hasDerivAt
  have ha := (hc.differentiable_deriv_two t).hasDerivAt
  have hD := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDv := hD.hasFDerivAt.comp_hasDerivAt t (f := Q ∘ γ) hQ
  have hr := hDv.clm_apply (Q.hasFDerivAt.comp_hasDerivAt t ha)
  have hl := (innerSL ℝ m).hasFDerivAt.comp_hasDerivAt t ha
  have he' := (trace_velocity_eq hc hv he).deriv_eq
  exact hl.deriv.symm.trans (he'.trans hr.deriv)

end RemovableSingularityLean.RemovalCriteria
