/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogError
import RemovableSingularityLean.OneSidedCurvature.TubeLogAbsorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the summed first-order Jacobi errors

§4. Spend the positive defect term after summing all
three tested component equations. The cost is independent of η and τ.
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

theorem tube_log_lower {K c C : ℝ} (hK : 0 < K) (hc : 0 < c) (hC : 0 < C) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {s d u η ξ a : ℝ} {M J : Fin 3 → ℝ},
      0 < s → 0 ≤ d → u ∈ Icc (0 : ℝ) 2 → u ^ 2 ≤ K * s → η ∈ Ioo (0 : ℝ) 1 →
      (∀ i, M i - ((K ^ 3 + 2 * K ^ 2) * (d + u) * u / s + K ^ 3 * (1 + d ^ 2)) ≤ J i) →
      c * η ^ 2 * d ^ 2 / s - ξ * η ^ 2 * a ^ 2 - C * (1 + d ^ 2) ≤ η * ∑ i, M i →
      -(ξ * η ^ 2 * a ^ 2) - B₀ * (1 + d ^ 2) ≤ η * ∑ i, J i := by
  let L := K ^ 3 + 2 * K ^ 2
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨R,hR,hy⟩ := tube_log_absorb (by positivity : 0 < 3 * L) hK hc
  refine ⟨C + R + 3 * K ^ 3,by positivity,?_⟩
  intro s d u η ξ a M J hs hd hu hku hη hJ hM
  have he := hη.1
  have hu₀ := hu.1
  have hsum : (∑ i, M i) - 3 * (L * (d + u) * u / s + K ^ 3 * (1 + d ^ 2)) ≤ ∑ i, J i := by
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,L] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hJ i)
  have h₁ : η * (3 * L * (d + u) * u) ≤ c * η ^ 2 * d ^ 2 + R * s * (1 + d ^ 2) := by
    refine le_trans ?_ (hy ⟨hη.1.le,hη.2.le⟩ hs hu hku hd)
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ η * (3 * L * (d + u) * u))
      (le_add_of_nonneg_right (show 0 ≤ d + u by positivity))
    exact h.trans_eq (by ring)
  have h₂ : η * (3 * L * (d + u) * u) / s ≤ c * η ^ 2 * d ^ 2 / s + R * (1 + d ^ 2) := by
    refine (div_le_div_of_nonneg_right h₁ hs.le).trans_eq ?_
    rw [add_div,mul_right_comm R s,mul_div_cancel_right₀ _ hs.ne']
  have h₃ := mul_le_of_le_one_left (by positivity : 0 ≤ K ^ 3 * (1 + d ^ 2)) hη.2.le
  simp only [div_eq_mul_inv] at h₂ hM hsum
  linarith only [hM,h₂,h₃,mul_le_mul_of_nonneg_left hsum he.le]

end RemovableSingularityLean.OneSidedCurvature
