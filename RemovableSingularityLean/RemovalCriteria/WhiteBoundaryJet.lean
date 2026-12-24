/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteBoundary
public import RemovableSingularityLean.RemovalCriteria.WhiteAcceleration
public import RemovableSingularityLean.RemovalCriteria.WhiteTrace
public import RemovableSingularityLean.RemovalCriteria.WhiteCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Derivative bounds for the cylindrical boundary data

§3. In the actual angular parameter, the horizontal velocity and
acceleration both have norm r. The normal part of the full velocity
vanishes, while the normal acceleration costs the curvature times
the squared speed. Small tilt absorbs the two vertical derivatives.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {hs : embedded_surface S} {x n : E3} {r δ : ℝ}

private theorem vertical_bound (hs : embedded_surface S) (hx : x ∈ S) (hn : ‖n‖ = 1)
    (ht : ‖surfaceProjection hs x n‖ ≤ δ)
    {a v : E3} {b : ℝ} (ha : ‖a‖ = r) (ho : ⟪a, n⟫ = 0) (hv : v = a + b • n) :
    ‖v‖ ≤ r + |b| ∧ |b| ≤ ‖v - surfaceProjection hs x v‖ + (r + |b|) * δ := by
  have hb : ‖v‖ ≤ r + |b| := by
    rw [hv]
    simpa only [ha, norm_smul, hn, mul_one, Real.norm_eq_abs] using norm_add_le a (b • n)
  refine ⟨hb, ?_⟩
  have he : b = ⟪v - surfaceProjection hs x v, n⟫ + ⟪v, surfaceProjection hs x n⟫ := by
    obtain ⟨f, hf⟩ := hs _ hx
    rw [inner_sub_left, surfaceProjection_of_equation hs hx hf,
      Submodule.inner_starProjection_left_eq_right, sub_add_cancel, hv, inner_add_left,
      real_inner_smul_left, ho, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, zero_add]
  conv_lhs => rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [hn, mul_one] using abs_real_inner_le_norm (v - surfaceProjection hs x v) n
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hb ht (norm_nonneg _) ((norm_nonneg _).trans hb))

private theorem vertical_jet (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hr : 0 < r) (hd' : δ ≤ 1 / 2)
    (ht : ‖surfaceProjection hs x n‖ ≤ δ) (hk : r * gapBaseCurvature S x ≤ δ)
    {v w a c : E3} {b d : ℝ} (ha : ‖a‖ = r) (hc : ‖c‖ = r)
    (han : ⟪a, n⟫ = 0) (hcn : ⟪c, n⟫ = 0)
    (hv : v = a + b • n) (hw : w = c + d • n)
    (hv' : surfaceProjection hs x v = v)
    (hw' : ‖w - surfaceProjection hs x w‖ ≤ gapBaseCurvature S x * ‖v‖ ^ 2) :
    |b| ≤ 2 * δ * r ∧ |d| ≤ 10 * δ * r := by
  obtain ⟨hv₁, hv₂⟩ := vertical_bound hs hx hn ht ha han hv
  rw [hv', sub_self, norm_zero] at hv₂
  have hb : |b| ≤ 2 * δ * r := by
    linarith only [hv₂, mul_le_mul_of_nonneg_left hd' (abs_nonneg b)]
  have hs' : ‖v‖ ≤ 2 * r := by linarith only [hv₁, hb, mul_le_mul_of_nonneg_right hd' hr.le]
  have hacc : ‖w - surfaceProjection hs x w‖ ≤ 4 * δ * r := by
    refine hw'.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hs' 2) (gapBaseCurvature_nonneg _ _)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hk hr.le]
  have hw₂ := (vertical_bound hs hx hn ht hc hcn hw).2
  exact ⟨hb, by linarith only [hw₂, hacc, mul_le_mul_of_nonneg_left hd' (abs_nonneg d)]⟩

private theorem trace_deriv {a : ℝ → E3} {b : ℝ → ℝ} (n : E3)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    deriv (fun t => a t + b t • n) = fun t => deriv a t + deriv b t • n := by
  ext1 t
  exact ((ha t).hasDerivAt.add ((hb t).hasDerivAt.smul_const n)).deriv

/-- A continuous graph on the actual surface has two continuous angular
derivatives. Their magnitudes are controlled by the tilt and curvature
on that graph, uniformly in the angle and component. -/
theorem white_boundary_jet (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hr : 0 < r) (hd : δ ≤ 1 / 2)
    (i : ℂ →ₗᵢ[ℝ] E3) (hi : ∀ w : E3, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w)
    (w : Circle → ℝ) (hw : Continuous w)
    (hgraph : ∀ u : Circle,
      let z := r • i u.val + w u • n
      z ∈ S ∧ ‖surfaceProjection hs z n‖ ≤ δ ∧ r * gapBaseCurvature S z ≤ δ) :
    let b := fun t => w (Circle.exp t)
    ContDiff ℝ 2 b ∧ ∀ t, |deriv b t| ≤ 2 * δ * r ∧ |deriv (deriv b) t| ≤ 10 * δ * r := by
  intro b
  let a := fun t : ℝ => r • i (Circle.exp t).val
  let γ := fun t => a t + b t • n
  obtain ⟨ha, ha'⟩ := white_circle_derivatives i hi hr
  have hm (t) : γ t ∈ S := (hgraph (Circle.exp t)).1
  have hb : ContDiff ℝ 2 b := white_trace_contDiff hs hn ha (by unfold b; fun_prop) hm
    (fun t => (hgraph (Circle.exp t)).2.1.trans hd)
  have hc : ContDiff ℝ 2 γ := ha.add (hb.smul contDiff_const)
  have he : deriv γ = fun t => deriv a t + deriv b t • n :=
    trace_deriv n (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num))
  have he' : deriv (deriv γ) = fun t => deriv (deriv a) t + deriv (deriv b) t • n := by
    rw [he]
    exact trace_deriv n ha.differentiable_deriv_two hb.differentiable_deriv_two
  refine ⟨hb, ?_⟩
  intro t
  obtain ⟨hu, hv⟩ := white_trace_acceleration hs hc hm t
  obtain ⟨ha₁, ha₂, hn₁, hn₂⟩ := ha' t
  exact vertical_jet hs (hm t) hn hr hd (hgraph (Circle.exp t)).2.1 (hgraph (Circle.exp t)).2.2
    ha₁ ha₂ hn₁ hn₂ (congrFun he t) (congrFun he' t) hu hv

end RemovableSingularityLean.RemovalCriteria
