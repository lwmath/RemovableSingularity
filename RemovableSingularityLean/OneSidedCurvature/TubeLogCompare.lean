/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogFlux
import RemovableSingularityLean.OneSidedCurvature.TubeLogSum
import RemovableSingularityLean.OneSidedCurvature.TubeLogLower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jacobi test for the logarithmic tilt

§4. Combine all three weak test densities before
integrating. A bounded error field acts on the gradient of the outer
test. Its sign is unrestricted.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_compare {K c C : ℝ} (hK : 0 < K) (hc : 0 < c) (hC : 0 < C) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {s d u η ξ q : ℝ} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
      {G A : E3 →L[ℝ] E3} {v T : E3} {W : Fin 3 → E3}
      {R : Fin 3 → E3 →L[ℝ] ℝ} {g : Fin 3 → ℝ},
      let b := fun i => ⟪b₃ i,A v⟫
      let X := fun i => G (b₃ i)
      let Y := G (A v)
      let Z := ∑ i, P (G (A (b₃ i))) (X i)
      let U := fun i => s⁻¹ • G (A (b₃ i)) - (2 * b i / s ^ 2) • Y
      let a := (2 * s)⁻¹ • T
      0 < s → 0 ≤ d → u ∈ Icc (0 : ℝ) 2 → u ^ 2 ≤ K * s → η ∈ Ioo (0 : ℝ) 1 →
      ‖P‖ ≤ K → (∀ x y, P x y = P y x) → ‖G‖ ≤ K * (d + u) → ‖v‖ ≤ u →
      ‖T - (2 : ℝ) • Y‖ ≤ K * u ^ 2 → |q| ≤ K * (1 + d ^ 2) →
      (∀ i, |b i| ≤ K * u ∧ ‖W i - U i‖ ≤ K * u / s ∧ ‖W i‖ ≤ K * (d + u) / s) →
      (∀ i, ‖R i‖ ≤ K * u ∧ |g i| ≤ K * (d + u)) →
      c * η ^ 2 * d ^ 2 / s - ξ * η ^ 2 * ‖a‖ ^ 2 - C * (1 + d ^ 2) ≤
        η * (Z / s - 2 * P Y Y / s ^ 2) →
      ∀ {ψ : ℝ}, 0 ≤ ψ → ∀ V : E3,
      let m := fun i => b i / s
      let D' := fun i => ψ • W i + m i • V
      let J := fun i => P (X i) (D' i) - q * ⟪b₃ i,v⟫ * (ψ * m i) - R i (D' i) + g i * (ψ * m i)
      η * P a V - 4 * K ^ 3 * η * ‖V‖ - ψ * (ξ * η ^ 2 * ‖a‖ ^ 2 + B₀ * (1 + d ^ 2)) ≤
        η * ∑ i, J i := by
  obtain ⟨B₁,hB,hlo⟩ := tube_log_lower hK hc hC
  refine ⟨B₁,hB,?_⟩
  intro s d u η ξ q P G A v T W R g b X Y Z U a hs hd hu hku hη hP hsym hG hv ht hq
    hW hR hcore ψ hψ V m D' J
  obtain ⟨hz,hy⟩ := tube_log_sum hsym G A v V s
  let L := fun i => P (X i) (W i) - q * ⟪b₃ i,v⟫ * m i - R i (W i) + g i * m i
  have he : -(ξ * η ^ 2 * ‖a‖ ^ 2) - B₁ * (1 + d ^ 2) ≤ η * ∑ i, L i := by
    refine hlo (M := fun i => P (X i) (U i)) hs hd hu hku hη ?_ ?_
    · intro i
      have hx : ‖X i‖ ≤ K * (d + u) := by
        simpa only [(b₃).orthonormal.1,mul_one] using G.le_of_opNorm_le hG (b₃ i)
      have hv' : |⟪b₃ i,v⟫| ≤ u := (abs_real_inner_le_norm _ _).trans
        (by rwa [(b₃).orthonormal.1,one_mul])
      exact tube_log_error hK hs hu.1 hd hku hP hx (hW i).2.2 (hW i).2.1
        (hW i).1 hv' (hR i).1 (hR i).2 hq
    exact hcore.trans_eq (congrArg (η * ·) hz.symm)
  have hf := tube_log_flux hK hs hu.1 hku hP ht (fun i => (hW i).1) (fun i => (hR i).1) V
  have hj (i) : J i = ψ * L i + (m i * P (X i) V - m i * R i V) := by
    simp only [J,D',L,map_add,map_smul,smul_eq_mul]
    ring
  have hy' : (∑ i, m i * P (X i) V) = P (s⁻¹ • Y) V := hy
  simp only [hj,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hy']
  have h₀ := hη.1
  linarith only [mul_le_mul_of_nonneg_left he hψ,
    mul_le_mul_of_nonneg_left (abs_le.mp hf).1 h₀.le]

end RemovableSingularityLean.OneSidedCurvature
