/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaCommute
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integration of the translation identity

§2. The derivatives of the scalar tests integrate to
zero. Antisymmetric derivatives of the covector tests against the
normal cancel in the weak identity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open Set Metric MeasureTheory Filter Topology

private theorem jo_scalar_test_zero {r : ℝ} {f : Plane → ℝ}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 f x)
    (hs : HasCompactSupport f) (ht : tsupport f ⊆ ball 0 r) (v : Plane) :
    (∫ x in ball 0 r, D f x v) = 0 := by
  have hf : ContDiff ℝ 1 f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport f
    · exact hc x (ball_subset_closedBall (ht hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport f) |>.eventually_mem hx]
        with y hy using image_eq_zero_of_notMem_tsupport hy
  have h := jo_disk_ibp (F := Function.const Plane (1 : ℝ)) (fun _ _ => contDiffAt_const)
    v hf hs ht
  simpa [fderiv_fun_const, eq_comm] using h

private theorem jo_apply_derivative_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Plane → V} {r : ℝ}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 f x) (v : Plane) :
    ContinuousOn (fun x => D f x v) (closedBall 0 r) := by
  intro x hx
  have h := (hc x hx).fderiv_right (m := 0) (by decide)
  exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt

/-- Integrate a pointwise identity modulo the scalar divergence
and the weak vector-covector commutators. -/
theorem jo_commute_sum {r : ℝ}
    {U : Fin 2 → Fin 2 → Plane → Space →L[ℝ] ℝ} {G : Fin 2 → Plane → ℝ}
    {N : Plane → Space} {L R : Plane → ℝ}
    (hU : ∀ j i, (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 (U j i) x) ∧
      HasCompactSupport (U j i) ∧ tsupport (U j i) ⊆ ball 0 r)
    (hG : ∀ j, (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 (G j) x) ∧
      HasCompactSupport (G j) ∧ tsupport (G j) ⊆ ball 0 r)
    (hN : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 N x)
    (hi : IntegrableOn L (ball 0 r))
    (he : ∀ x ∈ ball 0 r, (∑ j, (D (G j) x (e j) + ∑ i,
      (D (U j i) x (e j) (D N x (e i)) - D (U j i) x (e i) (D N x (e j))))) = R x - L x) :
    (∫ x in ball 0 r, L x) = ∫ x in ball 0 r, R x := by
  let C := fun j i x =>
    D (U j i) x (e j) (D N x (e i)) - D (U j i) x (e i) (D N x (e j))
  let H := fun j x => D (G j) x (e j) + ∑ i, C j i x
  have hint {f : Plane → ℝ} (hf : ContinuousOn f (closedBall 0 r)) :
      IntegrableOn f (ball 0 r) :=
    (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hC (j i) : ContinuousOn (C j i) (closedBall 0 r) := by
    have hu := jo_apply_derivative_continuous (hU j i).1
    have hn := jo_apply_derivative_continuous hN
    exact ((hu (e j)).clm_apply (hn (e i))).sub ((hu (e i)).clm_apply (hn (e j)))
  have hs (j) : ContinuousOn (fun x => ∑ i, C j i x) (closedBall 0 r) :=
    continuousOn_finsetSum _ (fun i _ => hC j i)
  have hD (j) := jo_apply_derivative_continuous (hG j).1 (e j)
  have hH (j) : ContinuousOn (H j) (closedBall 0 r) := (hD j).add (hs j)
  have hzero (j) : (∫ x in ball 0 r, H j x) = 0 := by
    unfold H
    rw [integral_add (hint (hD j)) (hint (hs j)),
      jo_scalar_test_zero (hG j).1 (hG j).2.1 (hG j).2.2, zero_add,
      integral_finsetSum _ (fun i _ => hint (hC j i))]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact jo_commute (fun x hx => (hU j i).1 x (ball_subset_closedBall hx))
      (hU j i).2.1 (hU j i).2.2 (fun x hx => hN x (ball_subset_closedBall hx)) (e i) (e j)
  have hall : ContinuousOn (fun x => ∑ j, H j x) (closedBall 0 r) :=
    continuousOn_finsetSum _ (fun j _ => hH j)
  calc
    _ = ∫ x in ball 0 r, (∑ j, H j x) + L x := by
      rw [integral_add (hint hall) hi, integral_finsetSum _ (fun j _ => hint (hH j)),
        Finset.sum_eq_zero (fun j _ => hzero j), zero_add]
    _ = _ := setIntegral_congr_fun measurableSet_ball fun x hx =>
      eq_sub_iff_add_eq.mp (he x hx)

end RemovableSingularityLean.LocalGeometry
