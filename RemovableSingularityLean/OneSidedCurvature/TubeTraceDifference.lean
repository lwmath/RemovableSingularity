/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTraceDiv
public import RemovableSingularityLean.OneSidedCurvature.TubeTraceMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the two anisotropic traces

§4. Subtract the equations before estimating their
coefficients. The norm of the surface shape never enters the bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_trace_difference {M : ℝ} (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ ball (0 : E3) 1, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
      (∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      tubeChordBounds F J₀ → ∀ {x y n N : E3} {A T : E3 →L[ℝ] E3},
      x ∈ closedBall 0 (1 / 2) → y ∈ closedBall 0 (1 / 2) →
      ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ → ‖T‖ ≤ M →
      joH F (x,n) + (∑ i, joP F (x,n) (A (b₃ i)) (b₃ i)) = 0 →
      joH F (y,N) + (∑ i, joP F (y,N) (T (b₃ i)) (b₃ i)) = 0 →
      let B := ((svProj n).comp (A - T)).comp (svProj n)
      |∑ i, joP F (x,n) (B (b₃ i)) (b₃ i)| ≤ C * (‖x - y‖ + ‖n - N‖) := by
  obtain ⟨L,hL,hmove⟩ := tube_trace_move_uniform hJ₀
  refine ⟨(1 + 3 * M) * L, by positivity, ?_⟩
  intro F hf hh hjet x y n N A T hx hy hn hN ha ht hx' hy' B
  obtain ⟨hH,hP⟩ := hmove hf hjet hx hy hn hN ha
  have hxB : x ∈ ball (0 : E3) 1 := closedBall_subset_ball (by norm_num) hx
  have hfn := hf x hxB n (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  let R := L * (‖x - y‖ + ‖n - N‖)
  let d := fun i => joP F (x,n) (T (b₃ i)) (b₃ i) - joP F (y,N) (T (b₃ i)) (b₃ i)
  have he : (∑ i, joP F (x,n) (B (b₃ i)) (b₃ i)) =
      -((joH F (x,n) - joH F (y,N)) + ∑ i, d i) := by
    unfold B d
    rw [tube_trace_project hfn (hh x hxB)]
    simp only [sub_apply,map_sub,Finset.sum_sub_distrib]
    linarith only [hx',hy']
  have hb (i : Fin 3) : |d i| ≤ R * M := by
    have hu : ‖b₃ i‖ = 1 := (b₃).orthonormal.1 i
    have hv := (T.le_opNorm (b₃ i)).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    rw [hu,mul_one] at hv
    refine (hP _ _).trans ?_
    rw [hu,mul_one]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hd : |∑ i, d i| ≤ 3 * (R * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [he,abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add hH hd).trans_eq ?_)
  unfold R
  ring

end RemovableSingularityLean.OneSidedCurvature
