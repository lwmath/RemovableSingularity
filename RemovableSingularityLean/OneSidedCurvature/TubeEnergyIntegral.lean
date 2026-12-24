/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyAt
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Integrating the stability comparison

§4. Only the combined weak integrands need to be
integrable. The angular coefficient is positive and the integral
of the stability density is nonnegative.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_energy_upper {K : ℝ}
    (hf : ∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hjet : tubeChordBounds F K) (x : E3) (hx : x ∈ closedBall (0 : E3) (1 / 2))
    (n : E3) (hn : ‖n‖ = 1) (G : E3) : joP F (x,n) G G ≤ K * ‖G‖ ^ 2 := by
  have hx' : x ∈ B := closedBall_subset_ball (by norm_num) hx
  have hf' := hf x hx' n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  rw [sq,← mul_assoc]
  exact (le_abs_self _).trans (joP_bound hf'
    (hjet x hx n (by rw [hn]; constructor <;> norm_num)).2.1 G G)

theorem tube_energy_integrate {J : Fin 3 → E3 → ℝ} {Q V H : E3 → ℝ} {C c : ℝ}
    (hc : 0 < c) (hV : IntegrableOn V M μ) (hH : IntegrableOn H M μ)
    (hQ : IntegrableOn Q M μ) (hpos : 0 ≤ ∫ y in M, Q y ∂μ)
    (hJ : ∀ i, IntegrableOn (J i) M μ ∧ (∫ y in M, J i y ∂μ) = 0)
    (h : ∀ᵐ y ∂(μ).restrict M, Q y - (∑ i, J i y) ≤ C * H y - c / 2 * V y) :
    (∫ y in M, V y ∂μ) ≤ C / (c/2) * (∫ y in M, H y ∂μ) := by
  have hi : ∀ i ∈ Finset.univ, Integrable (J i) ((μ).restrict M) := fun i _ => (hJ i).1
  have hj := integrable_finsetSum _ hi
  have he := integral_mono_ae (hQ.sub hj) ((hH.const_mul C).sub (hV.const_mul (c/2))) h
  simp only [Pi.sub_apply] at he
  rw [integral_sub hQ hj,integral_finsetSum _ hi,Finset.sum_eq_zero (fun i _ => (hJ i).2),
    integral_sub (hH.const_mul C) (hV.const_mul (c/2)),integral_const_mul,integral_const_mul] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  linarith only [hpos,he]

end RemovableSingularityLean.OneSidedCurvature
