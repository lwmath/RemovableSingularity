/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform lower bound for the energy of a normalized Hessian

At least one component has magnitude greater than 1/5 at the
center. A fixed modulus of continuity keeps its magnitude above
1/10 on a fixed smaller disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ


private theorem slope_radius (C : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧
      ∀ z ∈ ball (0 : Plane) d, C * dist z 0 ^ (1 / 2 : ℝ) ≤ 1 / 10 := by
  have hc : Continuous (fun z : Plane => C * dist z 0 ^ (1 / 2 : ℝ)) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      (fun _ => Or.inr (by norm_num)))
  obtain ⟨d, hd, he⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds
      (show C * dist (0 : Plane) 0 ^ (1 / 2 : ℝ) < 1 / 10 by
        rw [dist_self, Real.zero_rpow (by norm_num), mul_zero]
        norm_num)))
  exact ⟨min d (1/2), by positivity, min_le_right _ _, fun _ hz =>
    le_of_lt (he (ball_subset_ball (min_le_left _ _) hz))⟩

/-- Turn a uniform Hölder estimate and unit Hessian norm at the origin
into a lower bound independent of the solution. -/
theorem slope_mass (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (R : ℝ) (w : Plane → ℝ), 1 < R →
      (∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 w x) →
      ‖fderiv ℝ (fderiv ℝ w) 0‖ = 1 →
      (∀ x ∈ ball (0 : Plane) (1/2), ∀ y ∈ ball (0 : Plane) (1/2),
        ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤ C * dist x y ^ (1/2 : ℝ)) →
      ∃ i j, ε ≤ ∫ x in ball (0 : Plane) 1, |fderiv ℝ (fderiv ℝ w) x (e i) (e j)| ^ 2 := by
  obtain ⟨d, hd, hd', hδ⟩ := slope_radius C
  have hv : 0 < volume.real (ball (0 : Plane) d) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hd).ne' measure_ball_lt_top.ne
  refine ⟨volume.real (ball (0 : Plane) d) * (1/10)^2, by positivity, ?_⟩
  intro R w hR hw h0 hh
  let T := fderiv ℝ (fderiv ℝ w)
  obtain ⟨i, j, hij⟩ : ∃ i j, 1/5 < |T 0 (e i) (e j)| := by
    by_contra! h
    have := graphbound_bilinear_bound_of_basis (by norm_num : (0 : ℝ) ≤ 1/5) h
    change ‖T 0‖ = 1 at h0
    linarith
  refine ⟨i, j, ?_⟩
  let g := fun x => |T x (e i) (e j)| ^ 2
  have hi : IntegrableOn g (ball (0 : Plane) 1) := by
    have hc : ContinuousOn g (closedBall (0 : Plane) 1) := by
      intro x hx
      have h := hw x (closedBall_subset_ball hR hx)
      have h' := (h.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
      exact (((h'.continuousAt.clm_apply continuousAt_const).clm_apply
        continuousAt_const).abs.pow 2).continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have sub : ball (0 : Plane) d ⊆ ball 0 1 := ball_subset_ball (by linarith)
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
    (ae_of_all _ sub))
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hi.mono_set sub)
    measurableSet_ball fun x hx => ?_
  have hnorm : ‖T x - T 0‖ ≤ 1/10 :=
    (hh x (ball_subset_ball hd' hx) 0 (mem_ball_self (by norm_num))).trans (hδ x hx)
  have he := ((T x - T 0) (e i)).le_of_opNorm_le
    (((T x - T 0).le_opNorm (e i)).trans (mul_le_mul_of_nonneg_right hnorm
      (norm_nonneg _))) (e j)
  rw [(e).orthonormal.1 i, (e).orthonormal.1 j, mul_one, mul_one,
    sub_apply, sub_apply, Real.norm_eq_abs] at he
  apply pow_le_pow_left₀ (by norm_num)
  linarith [abs_sub_abs_le_abs_sub (T 0 (e i) (e j)) (T x (e i) (e j)),
    abs_sub_comm (T 0 (e i) (e j)) (T x (e i) (e j))]

end RemovableSingularityLean.LocalGeometry
