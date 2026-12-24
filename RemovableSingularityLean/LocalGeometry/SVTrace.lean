/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVFields
import RemovableSingularityLean.LocalGeometry.SVRadial
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import RemovableSingularityLean.LocalGeometry.JOJoint
import RemovableSingularityLean.LocalGeometry.JOFrame
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Traces in the Jacobi second variation

§2. Stationarity removes the vertical divergence.
The mixed derivatives without symmetry between horizontal and
vertical directions cancel after contraction with the shape operator.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open ContinuousLinearMap
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
local notation "J" => Function.uncurry F
variable {e : Fin 2 → E3} {T : E3 →L[ℝ] E3}
local notation "A" => (fun i => T (e i))
local notation "H" => D (D J) (x,n)
local notation "K" => D (D (D J)) (x,n)

private theorem sv_swap (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hs : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) (hz : T n = 0) :
    (∑ i, H (A i,0) (0,e i)) = ∑ i, H (e i,0) (0,A i) := by
  let L : E3 →L[ℝ] E3 × E3 := ContinuousLinearMap.inl ℝ E3 E3
  let R : E3 →L[ℝ] E3 × E3 := ContinuousLinearMap.inr ℝ E3 E3
  have ha i : ⟪n,A i⟫ = 0 := by rw [← hs, hz, inner_zero_left]
  have h (i) := jo_tangent_expansion hn he ht (ha i)
  have heq (i j) : ⟪A i,e j⟫ = ⟪A j,e i⟫ :=
    (hs _ _).trans (real_inner_comm _ _)
  change (∑ i, H (L (A i)) (R (e i))) = ∑ i, H (L (e i)) (R (A i))
  calc
    _ = ∑ i, H (L (∑ j, ⟪A i,e j⟫ • e j)) (R (e i)) := by simp only [h]
    _ = ∑ i, H (L (e i)) (R (∑ j, ⟪A i,e j⟫ • e j)) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [heq]
    _ = _ := by simp only [h]

private theorem sv_split (hg : ContDiffAt ℝ 3 J (x,n)) (v a w : E3) :
    D (svB F) (x,n) (v,a) w = H (v,0) (0,w) + joP F (x,n) a w := by
  have h : joP F (x,n) a w = H (0,a) (0,w) :=
    chart_vertical_hessian (hg.of_le (by decide)) a w
  rw [sv_dB hg, h, show (v,a) = (v, (0 : E3)) + ((0 : E3),a) by simp]
  simp only [map_add, add_apply]

theorem sv_trace_B (hg : ContDiffAt ℝ 3 J (x,n))
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hS : joCurvature F (x,n) e A = 0) :
    (∑ i, D (svB F) (x,n) (e i, A i) (e i)) = -svC F (x,n) n := by
  have hp i := joP_symmetric hg (A i) (e i)
  simp only [sv_split hg, hp, Finset.sum_add_distrib]
  unfold joCurvature at hS
  rw [joH_joint (hg.of_le (by decide)), jo_frame_trace hn he ht] at hS
  change _ = - H (n,0) (0,n)
  rw [eq_neg_iff_add_eq_zero, add_right_comm]
  exact hS

private theorem sv_split_C (hg : ContDiffAt ℝ 3 J (x,n)) (v a : E3) :
    D (svC F) (x,n) (v,a) v =
    K (n,0) (v,0) (0,v) + D (joP F) (x,n) (n,0) v a + H (a,0) (0,v) := by
  rw [sv_dC hg, joP_deriv hg, show (v,a) = (v, (0 : E3)) + ((0 : E3),a) by simp]
  simp only [map_add, add_apply]
  rw [(hg.fderiv_right (m := 2) (by decide)).isSymmSndFDerivAt (by norm_num)
    (v,0) (n,0), jo_third_cycle hg (n,0) (0,v) (0,a)]

theorem sv_trace_C (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hs : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) (hz : T n = 0) :
    (∑ i, D (svC F) (x,n) (e i,A i) (e i)) -
      (∑ i, D (svB F) (x,n) (e i,A i) (A i)) =
      -joQ F (x,n) e A - H (n,0) (n,0) := by
  simp only [sv_split_C hg, sv_split hg, Finset.sum_add_distrib, joQ, joR]
  rw [joH_deriv hg, jo_frame_trace hn he ht, sv_euler_dxx hg hh,
    sv_swap (F := F) (x := x) hn he ht hs hz]
  ring

end RemovableSingularityLean.LocalGeometry
