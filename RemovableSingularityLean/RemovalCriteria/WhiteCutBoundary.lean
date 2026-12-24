/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteHolder
public import RemovableSingularityLean.RemovalCriteria.SlideDisks
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary data of the inner piece at unit scale

§3. Rescale the actual height and its angular derivatives
by the same factor. Every point of the selected boundary circle then
lies on the zero graph of any family with these Dirichlet data.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus
open scoped RealInnerProductSpace

theorem white_cut_boundary {h ε : ℝ} (hh : 0 < h) {n : E3} (hn : ‖n‖ = 1)
    {A : Set E3} (j : ℂ →ₗᵢ[ℝ] E3) (e : A ≃ₜ Circle) (w : Circle → ℝ)
    (hj : ∀ z : E3, ⟪z,n⟫ = 0 ↔ ∃ a, j a = z) (hc : Continuous w)
    (he : ∀ u : Circle, (e.symm u).val = h • j u.val + w u • n)
    (hw : ∀ u, |w u| ≤ ε * h)
    (hb : let b := fun t => w (Circle.exp t)
      ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ ε * h ∧ |deriv (deriv b) t| ≤ ε * h) ∧
        ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ ε * h * |s - t| ^ (1 / 4 : ℝ)) :
    ∃ a : Circle → ℝ, Continuous a ∧ (∀ u, |a u| ≤ ε) ∧
      (let b := fun t => a (Circle.exp t)
       ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ ε ∧ |deriv (deriv b) t| ≤ ε) ∧
       ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ ε * |s - t| ^ (1 / 4 : ℝ)) ∧
      ∀ v : E3 → ℝ, (∀ u : Circle, v (j u.val) = a u) →
        ∀ x : E3, h • x ∈ A → RemovalCriteria.graphHeight n v x = 0 := by
  let a := fun u => h⁻¹ * w u
  have div {z : ℝ} (hz : |z| ≤ ε * h) : |h⁻¹ * z| ≤ ε := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh, mul_comm h]
  refine ⟨a, continuous_const.mul hc, fun u => div (hw u), ?_, ?_⟩
  · intro b
    let u := fun t => w (Circle.exp t)
    obtain ⟨hu, h₁, h₂⟩ := hb
    have h₃ : deriv b = fun t => h⁻¹ * deriv u t :=
      funext fun t => deriv_const_mul _ (hu.differentiable (by norm_num) t)
    have h₄ : deriv (deriv b) = fun t => h⁻¹ * deriv (deriv u) t := by
      rw [h₃]
      exact funext fun t => deriv_const_mul _ (hu.differentiable_deriv_two t)
    refine ⟨contDiff_const.mul hu, ?_, ?_⟩
    · intro t
      rw [h₄, h₃]
      exact ⟨div (h₁ t).1, div (h₁ t).2⟩
    · intro t s
      rw [h₄, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh,
        ← mul_assoc, mul_comm h ε]
      exact h₂ t s
  · intro v hv x hx
    let y : A := ⟨h • x,hx⟩
    let u := e y
    have heq : h • x = h • j u.val + w u • n := by
      simpa only [u, e.symm_apply_apply] using he u
    have hx' : x = j u.val + a u • n := by
      apply (smul_right_injective E3 hh.ne')
      change h • x = h • (j u.val + a u • n)
      rw [heq, smul_add, smul_smul, show h * a u = w u from mul_inv_cancel_left₀ hh.ne' _]
    have hjn : ⟪n,j u.val⟫ = 0 := (real_inner_comm _ _).trans ((hj _).mpr ⟨_,rfl⟩)
    rw [hx', graphHeight_translate hn, RemovalCriteria.graphHeight, hjn, zero_smul,
      sub_zero, hv, zero_sub, neg_add_cancel]

end RemovableSingularityLean.RemovalCriteria
