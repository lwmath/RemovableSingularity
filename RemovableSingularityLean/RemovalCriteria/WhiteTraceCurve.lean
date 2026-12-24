/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# The boundary trace in coordinates centered at a point

§3. After rescaling the cylinder radius to one, translate the
trace to the origin at a chosen parameter. Bounds for the first two
vertical derivatives control the chord and the velocity change.
The base acceleration is minus the base circle itself.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open scoped RealInnerProductSpace

private theorem unit_circle_acceleration (i : ℂ →ₗᵢ[ℝ] E3) :
    let a := fun s : ℝ => i (Circle.exp s).val
    ∀ s, deriv (deriv a) s = -a s := by
  intro a
  let u := fun s : ℝ => (Circle.exp s).val
  have hu (s : ℝ) : HasDerivAt u (u s * Complex.I) s := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using!
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
  have hd {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (h : HasDerivAt f v s) :
      deriv (fun r => i (f r)) s = i v :=
    (i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h).deriv
  have hv : deriv a = fun s => i (u s * Complex.I) := funext fun s => hd (hu s)
  intro s
  rw [hv, hd ((hu s).mul_const Complex.I), mul_assoc, Complex.I_mul_I, mul_neg_one, map_neg]

private theorem trace_distance {f : ℝ → E3} {C : ℝ} (hf : Differentiable ℝ f)
    (hc : ∀ s, ‖deriv f s‖ ≤ C) (s t : ℝ) : ‖f s - f t‖ ≤ C * |s - t| := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => hf r) (fun r _ => hc r) (Set.mem_univ t) (Set.mem_univ s)

/-- Estimates for the translated angular trace on the unit cylinder. -/
theorem white_trace_curve {n : E3} (hn : ‖n‖ = 1) (i : ℂ →ₗᵢ[ℝ] E3)
    (hi : ∀ w : E3, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b)
    (hs : ∀ t, |deriv b t| ≤ 1 ∧ |deriv (deriv b) t| ≤ 1) (t : ℝ) :
    let a := fun s : ℝ => i (Circle.exp s).val
    let γ := fun s => a s + b s • n - (a t + b t • n)
    ContDiff ℝ 2 γ ∧ γ t = 0 ∧ ∀ s, ‖γ s‖ ≤ 2 * |s - t| ∧ ‖deriv γ s‖ ≤ 2 ∧
      ‖deriv (deriv γ) s‖ ≤ 2 ∧ ‖deriv γ t - deriv γ s‖ ≤ 2 * |s - t| ∧
      ‖deriv (deriv a) t - deriv (deriv a) s‖ ≤ |s - t| ∧
      deriv (deriv γ) s = deriv (deriv a) s + deriv (deriv b) s • n := by
  intro a γ
  have h := white_circle_derivatives i hi zero_lt_one
  simp only [one_smul] at h
  obtain ⟨ha, ha'⟩ := h
  have hc : ContDiff ℝ 2 γ := (ha.add (hb.smul contDiff_const)).sub contDiff_const
  have hz : γ t = 0 := sub_self _
  have hv : deriv γ = fun s => deriv a s + deriv b s • n := by
    funext s
    have hu := (ha.differentiable (by norm_num) s).hasDerivAt
    have hw := (hb.differentiable (by norm_num) s).hasDerivAt.smul_const n
    exact ((hu.add hw).sub_const (a t + b t • n)).deriv
  have hw : deriv (deriv γ) = fun s => deriv (deriv a) s + deriv (deriv b) s • n := by
    rw [hv]
    funext s
    exact ((ha.differentiable_deriv_two s).hasDerivAt.add
      ((hb.differentiable_deriv_two s).hasDerivAt.smul_const n)).deriv
  have hbound {v : E3} {r : ℝ} (hv' : ‖v‖ = 1) (hr : |r| ≤ 1) : ‖v + r • n‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [hv', norm_smul, hn, mul_one, Real.norm_eq_abs]
    exact (add_le_add le_rfl hr).trans_eq one_add_one_eq_two
  have hv' (s : ℝ) : ‖deriv γ s‖ ≤ 2 := by
    rw [hv]
    exact hbound (ha' s).1 (hs s).1
  have hw' (s : ℝ) : ‖deriv (deriv γ) s‖ ≤ 2 := by
    rw [hw]
    exact hbound (ha' s).2.1 (hs s).2
  refine ⟨hc, hz, fun s => ⟨?_, hv' s, hw' s, ?_, ?_, congrFun hw s⟩⟩
  · simpa only [hz, sub_zero] using trace_distance (hc.differentiable (by norm_num)) hv' s t
  · rw [norm_sub_rev]
    exact trace_distance hc.differentiable_deriv_two hw' s t
  · rw [unit_circle_acceleration i t, unit_circle_acceleration i s, neg_sub_neg]
    simpa only [one_mul] using trace_distance (ha.differentiable (by norm_num))
      (fun r => (ha' r).1.le) s t

end RemovableSingularityLean.RemovalCriteria