/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakHessian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar operator norm moments from the four entries

§2. The largest entry may vary with the base point.
A sum of all four powers avoids choosing that entry measurably.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local notation "Bilin" => Plane →L[ℝ] Plane →L[ℝ] ℝ
local notation "Index" => Fin 2 × Fin 2

private theorem nh_moment_pointwise (T : Bilin) (n : ℕ) :
    ‖T‖ ^ n ≤ 4 ^ n * ∑ p : Index, |T (e p.1) (e p.2)| ^ n := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Index))
    (fun p => |T (e p.1) (e p.2)|) Finset.univ_nonempty
  have hb : ‖T‖ ≤ 4 * |T (e p.1) (e p.2)| :=
    graphbound_bilinear_bound_of_basis (abs_nonneg _) (fun i j => hmax (i, j) (Finset.mem_univ _))
  refine (pow_le_pow_left₀ (norm_nonneg T) hb n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun q : Index => |T (e q.1) (e q.2)| ^ n)
    (fun _ _ => pow_nonneg (abs_nonneg _) n) hp) (by positivity)

theorem nh_moment_norm {T : Plane → Bilin} {r B : ℝ} {n : ℕ}
    (hc : ContinuousOn T (closedBall 0 r))
    (hb : ∀ i j, (∫ x in ball 0 r, |T x (e i) (e j)| ^ n) ≤ B) :
    (∫ x in ball 0 r, ‖T x‖ ^ n) ≤ 4 ^ n * (4 * B) := by
  let g := fun p : Index => fun x => |T x (e p.1) (e p.2)| ^ n
  have hc' : ContinuousOn (fun x => ‖T x‖) (closedBall 0 r) := by
    exact ContinuousOn.norm (f := T) hc
  have hI : IntegrableOn (fun x => ‖T x‖ ^ n) (ball 0 r) :=
    ((hc'.pow n).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hg (p : Index) : IntegrableOn (g p) (ball 0 r) := by
    have hg' : ContinuousOn (g p) (closedBall 0 r) :=
      ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const).abs.pow n
    exact (hg'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsum : IntegrableOn (fun x => ∑ p, g p x) (ball 0 r) :=
    integrable_finsetSum _ fun p _ => hg p
  calc
    _ ≤ ∫ x in ball 0 r, 4 ^ n * ∑ p, g p x :=
      setIntegral_mono_on hI (hsum.const_mul _) measurableSet_ball fun x _ =>
        nh_moment_pointwise (T x) n
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun p _ => hg p)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ ∑ _p : Index, B := Finset.sum_le_sum fun p _ => hb p.1 p.2
        _ = 4 * B := by simp [nsmul_eq_mul]

end RemovableSingularityLean.LocalGeometry
