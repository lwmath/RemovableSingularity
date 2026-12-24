/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTNormBase
import RemovableSingularityLean.LocalGeometry.DTNormUnit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear dependence on the height scale

§2. Normalize the difference by its positive height
scale before using the interior estimates. The constants are chosen
before both the solution and the scale.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Interior W^{2,p} and C^{1,γ} control from the height, gradient and
bounded elliptic contraction at the same scale. The matrix need only
be Lipschitz and the right side need only be bounded. -/
theorem dt_norm {r R ν K p γ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : E → Mat) (v : E → ℝ) (B : ℝ), 0 < B →
      (∀ y ∈ ball (0 : E) R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 R, |v y| ≤ K * B ∧ ‖D v y‖ ≤ K * B) →
      (∀ y ∈ ball 0 R, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) →
      (∀ y ∈ ball 0 R, ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * z i * z j) →
      (∀ y ∈ ball 0 R, |∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)| ≤ K * B) →
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R, ∀ i j, |A y i j - A z i j| ≤ K * dist y z) →
      dtNormBound v r p γ (C * B) := by
  obtain ⟨C,hC,h⟩ := dt_norm_unit hr hrR hν hK hp hγ hγ'
  refine ⟨C,hC,?_⟩
  intro A v B hB hc hb ha he hf hl
  have hn {a : ℝ} (h : a ≤ K * B) : B⁻¹ * a ≤ K := by
    rw [inv_mul_le_iff₀ hB, mul_comm B]
    exact h
  have hs : D (D (B⁻¹ • v)) = B⁻¹ • D (D v) := by
    rw [fderiv_const_smul_field]
    exact fderiv_const_smul_field (f := D v) B⁻¹
  have hb' (y) (hy : y ∈ ball (0 : E) R) :
      |(B⁻¹ • v) y| ≤ K ∧ ‖D (B⁻¹ • v) y‖ ≤ K := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hB),
      fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    exact ⟨hn (hb y hy).1, hn (hb y hy).2⟩
  have hf' (y) (hy : y ∈ ball (0 : E) R) :
      |∑ i, ∑ j, A y i j * D (D (B⁻¹ • v)) y (e i) (e j)| ≤ K := by
    rw [show (∑ i, ∑ j, A y i j * D (D (B⁻¹ • v)) y (e i) (e j)) =
        B⁻¹ * (∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)) by
      simp only [hs, Pi.smul_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm B⁻¹], abs_mul, abs_of_pos (inv_pos.mpr hB)]
    exact hn (hf y hy)
  have h' := h A (B⁻¹ • v) (fun y hy => (hc y hy).const_smul B⁻¹) hb' ha he hf' hl
  simpa only [smul_inv_smul₀ hB.ne'] using dt_norm_smul hB h'

end RemovableSingularityLean.LocalGeometry
