/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakQuotient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RemovableSingularityLean.LocalGeometry.GBWeakHolder
import Mathlib.Tactic.Linarith

/-!
# Hölder bounds for the original Hessian

Pass the uniform Hölder estimates for the first derivatives of
forward quotients to the original C² graph and control the operator
norm of the Hessian by its four entries.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem linear_bound_of_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Plane →L[ℝ] E} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖L (e i)‖ ≤ C) :
    ‖L‖ ≤ 2 * C := by
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  conv_lhs => rw [← (e).sum_repr x, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖x‖ * C) ?_).trans ?_)
  · intro i _
    rw [map_smul, norm_smul, EuclideanSpace.basisFun_repr]
    exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (norm_nonneg _) (norm_nonneg _)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_smul]
    ring_nf
    exact le_rfl

/-- Estimate the operator norm of a planar bilinear form from its entries. -/
theorem graphbound_bilinear_bound_of_basis {B : Plane →L[ℝ] Plane →L[ℝ] ℝ} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i j, |B (e i) (e j)| ≤ C) : ‖B‖ ≤ 4 * C := by
  rw [show 4 * C = 2 * (2 * C) by ring]
  apply linear_bound_of_basis (by positivity)
  intro i
  apply linear_bound_of_basis hc
  intro j
  rw [Real.norm_eq_abs]
  exact h i j

/-- Uniform Zygmund bounds for quotient gradients give the operator
norm estimate of §2 for all real exponents below one. -/
theorem graph_hessian_holder_of_quotients {r R d K M γ : ℝ} (hr : r < R) (hd : 0 < d)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane → ℝ,
      (∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u x) →
      (∀ k : Fin 2, ∀ᶠ t : ℝ in 𝓝[>] 0,
        let w := fun x => (u (x + t • (e k)) - u x) / t
        (∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ w x‖ ≤ K) ∧
        ∀ j : Fin 2, ∀ x ∈ ball (0 : Plane) R, ∀ h : Plane, ‖h‖ ≤ d →
          |fderiv ℝ w (x + h) (e j) + fderiv ℝ w (x - h) (e j) -
            2 * fderiv ℝ w x (e j)| ≤ M * ‖h‖) →
      ∀ x ∈ ball (0 : Plane) r, ∀ y ∈ ball (0 : Plane) r,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * dist x y ^ γ := by
  obtain ⟨C, hc, h⟩ := exists_holder_bound_of_zygmund Plane hr hd hK hM hγ hγ'
  refine ⟨4 * C, by positivity, ?_⟩
  intro u hu hq x hx y hy
  rw [mul_assoc]
  apply graphbound_bilinear_bound_of_basis (by positivity)
  intro i j
  simp only [sub_apply]
  have hx' := hu x (ball_subset_ball hr.le hx)
  have hy' := hu y (ball_subset_ball hr.le hy)
  have ht := ((graph_quotient_gradient_tendsto hx' (e i) (e j)).sub
    (graph_quotient_gradient_tendsto hy' (e i) (e j))).abs
  apply le_of_tendsto ht
  filter_upwards [hq i] with t ht'
  let w := fun x => (u (x + t • (e i)) - u x) / t
  refine h (fun x => fderiv ℝ w x (e j)) ?_ (fun z hz a ha _ _ => ht'.2 j z hz a ha)
    x hx y hy
  intro z hz
  have he := (fderiv ℝ w z).le_of_opNorm_le (ht'.1 z hz) (e j)
  rwa [Real.norm_eq_abs, (e).orthonormal.1 j, mul_one] at he

end RemovableSingularityLean.LocalGeometry
