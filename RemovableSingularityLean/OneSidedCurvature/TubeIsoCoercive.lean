/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Coercivity of the trace in the isolation estimate

In an orthonormal eigenbasis of the first factor, each summand is
bounded below by the product of the two ellipticity constants times
the squared length of a column. For two tangential factors, extend
the first one in the normal direction before diagonalizing.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem tube_iso_norm (L : E3 →L[ℝ] E3) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ‖L‖ ^ 2 ≤ ∑ i, ‖L (b i)‖ ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  calc
    ‖L v‖ = ‖∑ i, ⟪b i,v⟫ • L (b i)‖ := by
      simpa only [map_sum, map_smul] using congrArg (fun w => ‖L w‖) (b.sum_repr' v).symm
    _ ≤ ∑ i, ‖⟪b i,v⟫ • L (b i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖L (b i)‖ * ‖⟪b i,v⟫‖ :=
      Finset.sum_congr rfl fun _ _ => by rw [norm_smul, mul_comm]
    _ ≤ _ := by
      simpa only [b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _)] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖L (b i)‖) (fun i => ‖⟪b i,v⟫‖)

private theorem tube_iso_trace (A R L : E3 →L[ℝ] E3) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    (∑ i, ⟪R (L (A (b i))),L (b i)⟫) = ∑ i, ⟪R (L (A (b₃ i))),L (b₃ i)⟫ := by
  let T := ((R.comp (L.comp A)).adjoint.comp L).toLinearMap
  have he (v : E3) : ⟪v,T v⟫ = ⟪R (L (A v)),L v⟫ :=
    ContinuousLinearMap.adjoint_inner_right (R.comp (L.comp A)) v (L v)
  simpa only [he] using (T.trace_eq_sum_inner b).symm.trans (T.trace_eq_sum_inner b₃)

/-- A coercive ambient factor and a factor coercive on the range of
the comparison map control the square of its operator norm. -/
theorem tube_iso_coercive {A R L : E3 →L[ℝ] E3} {n : E3} {l : ℝ}
    (hl : 0 < l) (hs : A.toLinearMap.IsSymmetric)
    (hA : ∀ v, l * ‖v‖ ^ 2 ≤ ⟪A v,v⟫)
    (hR : ∀ v, ⟪n,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ ⟪R v,v⟫)
    (hL : ∀ v, ⟪n,L v⟫ = 0) :
    l ^ 2 * ‖L‖ ^ 2 ≤ ∑ i, ⟪R (L (A (b₃ i))),L (b₃ i)⟫ := by
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let b := hs.eigenvectorBasis hdim
  refine (mul_le_mul_of_nonneg_left (tube_iso_norm L b) (sq_nonneg l)).trans ?_
  rw [← tube_iso_trace A R L b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : A (b i) = (hs.eigenvalues hdim i : ℝ) • b i := hs.apply_eigenvectorBasis hdim i
  have hi := hA (b i)
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
    one_pow, mul_one, mul_one] at hi
  rw [he, map_smul, map_smul, real_inner_smul_left, sq l, mul_assoc]
  exact mul_le_mul hi (hR _ (hL (b i))) (mul_nonneg hl.le (sq_nonneg _)) (hl.le.trans hi)

/-- For an elliptic tangential factor, its action in the normal
direction may be extended without changing the contracted trace. -/
theorem tube_iso_coercive_tangent {R L : E3 →L[ℝ] E3} {n : E3} {l : ℝ}
    (hl : 0 < l) (hn : ‖n‖ = 1) (hs : R.toLinearMap.IsSymmetric) (hr : R n = 0)
    (hR : ∀ v, ⟪n,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ ⟪R v,v⟫)
    (hz : L n = 0) (hL : ∀ v, ⟪n,L v⟫ = 0) :
    l ^ 2 * ‖L‖ ^ 2 ≤ ∑ i, ⟪R (L (R (b₃ i))),L (b₃ i)⟫ := by
  let A := R + l • ((innerSL ℝ n).smulRight n)
  have he (v : E3) : A v = R v + l • (⟪n,v⟫ • n) := rfl
  have hsym (v w : E3) : ⟪R v,w⟫ = ⟪v,R w⟫ := hs v w
  have hAs : A.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪A v,w⟫ = ⟪v,A w⟫
    rw [he, he, inner_add_left, inner_add_right, hsym, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm n v, mul_comm ⟪n,v⟫]
  have hA (v : E3) : l * ‖v‖ ^ 2 ≤ ⟪A v,v⟫ := by
    have ht : ⟪n,v - ⟪n,v⟫ • n⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn, one_pow, mul_one, sub_self]
    have hv : ‖v - ⟪n,v⟫ • n‖ ^ 2 = ‖v‖ ^ 2 - ⟪n,v⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, ht,
        mul_zero, sub_zero, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm n v, sq ⟪n,v⟫]
    have h := hR _ ht
    rw [hv, map_sub, map_smul, hr, smul_zero, sub_zero, inner_sub_right,
      real_inner_smul_right, hsym v n, hr, inner_zero_right, mul_zero, sub_zero,
      mul_sub] at h
    rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← sq]
    exact sub_le_iff_le_add.mp h
  have heq (v : E3) : L (A v) = L (R v) := by
    rw [he, map_add, map_smul, map_smul, hz, smul_zero, smul_zero, add_zero]
  simpa only [heq] using tube_iso_coercive hl hAs hA hR hL

end RemovableSingularityLean.OneSidedCurvature
