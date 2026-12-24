/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Smooth functions of the graph slope

For the normal in §2, bound both the composition
and its first derivative using the slope and Hessian as a single jet.
The range of the smooth function can be scalar or vector valued.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)
local notation "Jet" => Dual × Hess
local notation "D" => fderiv ℝ

/-- The Hölder constant is uniform on the closed ball of admissible jets. -/
theorem nh_field_compose {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Dual → F} (hA : ContDiff ℝ 2 A) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set E) (γ : ℝ) (u : E → ℝ),
      (∀ x ∈ U, ContDiffAt ℝ 2 u x) →
      nhBound U γ L (fun x => (D u x, D (D u) x)) →
      let f := fun x => A (D u x)
      (∀ x ∈ U, ContDiffAt ℝ 1 f x) ∧ nhBound U γ C f ∧ nhBound U γ C (D f) := by
  let G := fun j : Jet => (A j.1, (D A j.1).comp j.2)
  have hc : ContDiff ℝ 1 G :=
    ((hA.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp contDiff_fst).prodMk
      (((hA.fderiv_right (m := 1) le_rfl).comp contDiff_fst).clm_comp contDiff_snd)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Jet) L).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Jet) L).exists_bound_of_continuousOn
    (hc.continuous_fderiv one_ne_zero).continuousOn
  let M := max 1 K
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C := max B (M*L)
  have hC : M*L ≤ C := le_max_right _ _
  refine ⟨C,(mul_pos hM hL).trans_le hC,?_⟩
  intro U γ u hu hj f
  let J := fun x => (D u x, D (D u) x)
  have hmem (x) (hx : x ∈ U) : J x ∈ closedBall (0 : Jet) L := by
    rw [mem_closedBall]
    exact (dist_zero_right (J x)).trans_le (hj.1 x hx)
  have hp (x) (hx : x ∈ U) := (hu x hx).fderiv_right (m := 1) le_rfl
  have he (x) (hx : x ∈ U) : G (J x) = (f x, D f x) := by
    have h := (hA.differentiable (by decide) (D u x)).hasFDerivAt.comp x
      ((hp x hx).differentiableAt one_ne_zero).hasFDerivAt
    exact Prod.ext rfl h.fderiv.symm
  have hb (x) (hx : x ∈ U) : ‖f x‖ ≤ C ∧ ‖D f x‖ ≤ C := by
    have h := (hB _ (hmem x hx)).trans (le_max_left B (M*L))
    rw [he x hx, Prod.norm_def] at h
    exact max_le_iff.mp h
  have hd (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      ‖f x - f y‖ ≤ C * dist x y ^ γ ∧ ‖D f x - D f y‖ ≤ C * dist x y ^ γ := by
    have h := (convex_closedBall (0 : Jet) L).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable one_ne_zero z)
      (fun z hz => (hK z hz).trans (le_max_right 1 K)) (hmem y hy) (hmem x hx)
    have h' := h.trans (mul_le_mul_of_nonneg_left (hj.2 x hx y hy) hM.le)
    rw [he x hx, he y hy, Prod.norm_def, ← mul_assoc] at h'
    exact max_le_iff.mp (h'.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
  exact ⟨fun x hx => (hA.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt.comp x (hp x hx),
    ⟨fun x hx => (hb x hx).1, fun x hx y hy => (hd x hx y hy).1⟩,
    ⟨fun x hx => (hb x hx).2, fun x hx y hy => (hd x hx y hy).2⟩⟩

end RemovableSingularityLean.LocalGeometry
