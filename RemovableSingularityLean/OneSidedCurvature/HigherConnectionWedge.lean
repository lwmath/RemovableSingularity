/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWedge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Weak exterior derivative of the moving frame connection

§4. Sum the scalar product identities over the ambient
coordinates. The sign corresponds to pairing the derivative of the
first field with the second field.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ

/-- Weak exterior derivative of ω₀₁ = ⟨dE₀, E₁⟩ in planar coordinates.
The identity holds for any two C¹ fields, even before imposing the
orthonormality and tangency of a moving frame. -/
theorem weak_connection_wedge {r R : ℝ} {E : Fin 2 → Plane → Space} {ψ : Plane → ℝ}
    (hr : 0 < r) (hrR : r < R) (hE : ∀ i, ∀ x ∈ B R, ContDiffAt ℝ 1 (E i) x)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B r) :
    (∫ x in B r, ψ x * (⟪D (E 0) x (e 1), D (E 1) x (e 0)⟫ -
      ⟪D (E 0) x (e 0), D (E 1) x (e 1)⟫)) =
    -(∫ x in B r, D ψ x (e 0) * ⟪D (E 0) x (e 1), E 1 x⟫ -
      D ψ x (e 1) * ⟪D (E 0) x (e 0), E 1 x⟫) := by
  let c := fun i j x => ⟪b j, E i x⟫
  let d := fun i j k x => D (c i j) x (e k)
  have hc (i j) (x) (hx : x ∈ B R) : ContDiffAt ℝ 1 (c i j) x :=
    contDiffAt_const.inner ℝ (hE i x hx)
  have hd (i j k) : ContinuousOn (d i j k) (K r) := by
    intro x hx
    have h := (hc i j x (closedBall_subset_ball hrR hx)).fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have he (i j k) (x) (hx : x ∈ B r) : d i j k x = ⟪b j, D (E i) x (e k)⟫ := by
    have h := (hE i x (ball_subset_ball hrR.le hx)).differentiableAt one_ne_zero
    unfold d c
    rw [fderiv_inner_apply ℝ (differentiableAt_const (b j)) h, fderiv_const_apply, zero_apply,
      inner_zero_left, add_zero]
  have hsum (v w : Space) : ⟪v, w⟫ = ∑ j, ⟪b j, w⟫ * ⟪b j, v⟫ := by
    rw [real_inner_comm w v, ← (b).sum_inner_mul_inner w v]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm w]
  let P := fun j x => ψ x * (d 1 j 0 x * d 0 j 1 x - d 1 j 1 x * d 0 j 0 x)
  let Q := fun j x => c 1 j x * (D ψ x (e 0) * d 0 j 1 x - D ψ x (e 1) * d 0 j 0 x)
  have hP (j) : IntegrableOn (P j) (B r) :=
    ((hψ.continuous.continuousOn.mul (((hd 1 j 0).mul (hd 0 j 1)).sub
      ((hd 1 j 1).mul (hd 0 j 0)))).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hψ' (k) : ContinuousOn (fun x => D ψ x (e k)) (K r) :=
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hQ (j) : IntegrableOn (Q j) (B r) := by
    have h : ContinuousOn (c 1 j) (K r) := fun x hx =>
      (hc 1 j x (closedBall_subset_ball hrR hx)).continuousAt.continuousWithinAt
    exact ((h.mul (((hψ' 0).mul (hd 0 j 1)).sub ((hψ' 1).mul (hd 0 j 0)))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc
    _ = ∫ x in B r, ∑ j, P j x := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [hsum, hsum (D (E 0) x (e 0)), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [P, he _ _ _ x hx]
    _ = -(∫ x in B r, ∑ j, Q j x) := by
      rw [integral_finsetSum _ (fun j _ => hP j), integral_finsetSum _ (fun j _ => hQ j),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        contDiff_wedge_product hr hrR (hc 1 j) (hc 0 j) hψ hs ht
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [hsum (D (E 0) x (e 1)), hsum (D (E 0) x (e 0)), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Q, c, he _ _ _ x hx]
      ring

end RemovableSingularityLean.OneSidedCurvature
