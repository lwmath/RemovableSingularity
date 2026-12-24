/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakChain
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weak second derivatives of the unit normal on C² graphs

§2. Apply the vector-valued composition rule to the normalized
area vector. The weak third derivatives of the height are used with
the same ordering and test class as in the graph estimate.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Metric MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r : ℝ}

/-- Local W²ᵖ regularity for the upward normal of a C² graph with
Lᵖ weak third derivatives. All four weak second derivatives are
given simultaneously by explicit vector fields. -/
theorem jo_weak_normal
    {R : ℝ} (hr : r < R) (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ∀ x ∈ B R, ContDiffAt ℝ 2 u x)
    {g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ} (hg : ∀ i j k, MemLp (g i j k) p (μ r))
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      ∀ i j k, (∫ x in B r, g i j k x * φ x) =
        -(∫ x in B r, D (D u) x (e i) (e j) * D φ x (e k)))
    {I : Plane →ₗᵢ[ℝ] Space} {n : Space} (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, I w⟫ = 0) :
    let F := fun w => ‖n - I w‖⁻¹ • (n - I w)
    let N := fun x => F (gradient u x)
    let L := fun j x => D F (gradient u x) (e j)
    let T := fun i k x =>
      ∑ j, (g i j k x • L j x + D (D u) x (e i) (e j) • D (L j) x (e k))
    (∀ x ∈ B R, ‖N x‖ = 1 ∧ ∀ v, ⟪N x, I v + D u x v • n⟫ = 0) ∧
    MemLp N p (μ r) ∧ ∀ i k, MemLp (fun x => D N x (e i)) p (μ r) ∧ MemLp (T i k) p (μ r) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      (∫ x in B r, φ x • D N x (e i)) = -(∫ x in B r, D φ x (e i) • N x) ∧
      (∫ x in B r, φ x • T i k x) = -(∫ x in B r, D φ x (e k) • D N x (e i)) := by
  intro F N L T
  have he (w : Plane) : ⟪n, n - I w⟫ = 1 := by
    rw [inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]
  have hne (w : Plane) : n - I w ≠ 0 := by
    intro hz
    have := he w
    rw [hz, inner_zero_right] at this
    exact zero_ne_one this
  have hC : ContDiff ℝ 2 (fun w => n - I w) :=
    contDiff_const.sub I.toContinuousLinearMap.contDiff
  have hF : ContDiff ℝ 2 F :=
    ((hC.norm ℝ hne).inv (fun w => norm_ne_zero_iff.mpr (hne w))).smul hC
  refine ⟨?_, jo_weak_slope hr hp hu hg hw hF⟩
  intro x _
  constructor
  · unfold N F
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne _))]
  intro v
  unfold N F
  rw [real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_comm n _, he, inner_sub_left, hi, I.inner_map_map,
    inner_gradient_left, zero_sub, mul_one, neg_add_cancel, mul_zero]

end RemovableSingularityLean.LocalGeometry
