/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteTraceLift
import RemovableSingularityLean.RemovalCriteria.WhiteTraceModulus
import RemovableSingularityLean.RemovalCriteria.WhiteTraceCurve
import RemovableSingularityLean.RemovalCriteria.WhiteTraceIdentity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transferring the tangent graph estimate to a cylindrical trace

§3. Work at unit scale. The full angular trace need not lie on a
single tangent graph. A fixed interval around the central angle suffices.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : Plane) (1 / 16)

/-- Transfer the second derivative estimate from the center of the
tangent disk to the angular second derivative of the height. -/
theorem white_trace_holder {T : Set E3} {n m : E3} {C : ℝ} (hC : 0 ≤ C)
    (hn : ‖n‖ = 1) (j : ℂ →ₗᵢ[ℝ] E3) (hj : ∀ w : E3, ⟪w,n⟫ = 0 ↔ ∃ z, j z = w)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b)
    (hs : ∀ t, |deriv b t| ≤ 1 ∧ |deriv (deriv b) t| ≤ 1) (t : ℝ)
    (hT : ∀ s : ℝ, j (Circle.exp s).val + b s • n -
      (j (Circle.exp t).val + b t • n) ∈ T)
    {i : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ}
    (hm : ‖m‖ = 1) (hmn : 1 / 2 ≤ |⟪m,n⟫|)
    (hi : ∀ w, ⟪m,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : v 0 = 0) (hd : fderiv ℝ v 0 = 0)
    (hg : ∀ a ∈ D, ContDiffAt ℝ 2 v a ∧ ‖fderiv ℝ (fderiv ℝ v) a‖ ≤ 54 ∧
      ∀ᶠ z in 𝓝 (i a + v a • m), z ∈ T →
        i (i.toContinuousLinearMap.adjoint z) + v (i.toContinuousLinearMap.adjoint z) • m = z)
    (hK : ∀ a ∈ ball (0 : Plane) (1 / 32),
      ‖fderiv ℝ (fderiv ℝ v) a - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖a‖) :
    ∀ s : ℝ, |s - t| < 1 / 64 →
      |deriv (deriv b) s - deriv (deriv b) t| ≤ 2000 * (C + 1) * Real.sqrt |s - t| := by
  let a := fun s : ℝ => j (Circle.exp s).val
  let γ := fun s => a s + b s • n - (a t + b t • n)
  let Q := i.toContinuousLinearMap.adjoint
  obtain ⟨hc, ht, h⟩ := white_trace_curve hn j hj hb hs t
  have he := white_trace_lift (γ := γ) (v := v) hm hi hv hc.continuous ht
    (fun s => (h s).1) hT (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩)
  have hD (s) (hs : s ∈ ball t (1 / 64)) : Q (γ s) ∈ D :=
    ball_subset_ball (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) (he s hs).1
  have ha (s) (hs : s ∈ ball t (1 / 64)) := white_trace_identity
    (γ := γ) (t := s) (Q := Q) (m := m) hc (hg _ (hD s hs)).1
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hs) fun z hz => (he z hz).2)
  have ht' : t ∈ ball t (1 / 64) := mem_ball_self (by norm_num)
  have hA := ha t ht'
  have hq : Q (γ t) = 0 := by rw [show γ t = 0 from ht, map_zero]
  rw [hq, hd, zero_apply, add_zero, (h t).2.2.2.2.2] at hA
  intro s hst
  have hs' : s ∈ ball t (1 / 64) := by simpa only [mem_ball, Real.dist_eq] using hst
  obtain ⟨hx, hw, hbb, hvw, hab, hacc⟩ := h s
  have hB := ha s hs'
  rw [hacc] at hB
  rw [hacc] at hbb
  have hQ : ‖Q‖ ≤ 1 := by
    unfold Q
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact i.norm_toContinuousLinearMap_le
  have h0 : (0 : Plane) ∈ D := mem_ball_self (by norm_num)
  have hL : ‖fderiv ℝ v (Q (γ s))‖ ≤ 54 * ‖Q (γ s)‖ := by
    have hh := (convex_ball (0 : Plane) (1 / 16)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ v)
      (fun z hz => ((hg z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero) (fun z hz => (hg z hz).2.1) h0 (hD s hs')
    rwa [hd, sub_zero, sub_zero] at hh
  exact white_trace_modulus hm hmn hQ (abs_nonneg _) (by linarith) hC hx hab hbb
    (h t).2.1 hw hvw hL (hg _ h0).2.1 (hK _ (he s hs').1) hA hB

end RemovableSingularityLean.RemovalCriteria
