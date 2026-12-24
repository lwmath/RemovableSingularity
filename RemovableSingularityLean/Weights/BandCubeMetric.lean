/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoMetric
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fixed metric on a vertical list

§6. Embed the three-dimensional space with the extended
tensor at the anchor into the Euclidean target of the line theorem.
The same linear map works for every atom, including the face strip.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace LocalGeometry OneSidedCurvature Real
open scoped RealInnerProductSpace ContDiff

theorem band_cube_metric {F : E3 → E3 → ℝ} {x n : E3} {l L : ℝ}
    (hn : ‖n‖ = 1) (hl : 0 < l) (hl' : l ≤ 1) (hL : 1 ≤ L)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hP : ∀ v, ⟪n,v⟫ = 0 →
      l*‖v‖^2 ≤ joP F (x,n) v v ∧ joP F (x,n) v v ≤ L*‖v‖^2) :
    ∃ B : E3 →L[ℝ] E3, (∀ v w, ⟪B v,B w⟫ = joP F (x,n) v w + ⟪n,v⟫*⟪n,w⟫) ∧
      ∀ v, l*‖v‖^2 ≤ ‖B v‖^2 ∧ ‖B v‖^2 ≤ L*‖v‖^2 := by
  let A := tubeMetric F x n + (innerSL ℝ n).smulRight n
  have he (v w : E3) : ⟪A v,w⟫ = joP F (x,n) v w + ⟪n,v⟫*⟪n,w⟫ := by
    change ⟪tubeMetric F x n v + ⟪n,v⟫ • n,w⟫ = _
    rw [inner_add_left,tube_metric_inner,real_inner_smul_left]
  have hs : A.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪A v,w⟫ = ⟪v,A w⟫
    rw [real_inner_comm (A w) v,he,he,joP_symmetric hg,mul_comm ⟪n,v⟫]
  have hb (v : E3) : l*‖v‖^2 ≤ ⟪A v,v⟫ ∧ ⟪A v,v⟫ ≤ L*‖v‖^2 := by
    have ht : ⟪n,v - ⟪n,v⟫ • n⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hn,one_pow,mul_one,sub_self]
    have hv : ‖v - ⟪n,v⟫ • n‖ ^ 2 = ‖v‖ ^ 2 - ⟪n,v⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,real_inner_smul_left,ht,
        mul_zero,sub_zero,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,real_inner_comm n v,sq ⟪n,v⟫]
    have hp := hP _ ht
    have hzero : joP F (x,n) n = 0 := ContinuousLinearMap.ext fun w => (joP_radial hg hh w).1
    rw [hv,map_sub (joP F (x,n)),map_smul (joP F (x,n)),hzero,smul_zero,sub_zero,map_sub,map_smul,
      (joP_radial hg hh v).2,smul_zero,sub_zero] at hp
    rw [he,← sq]
    constructor <;> linarith only [hp,mul_le_mul_of_nonneg_right hl' (sq_nonneg ⟪n,v⟫),
      mul_le_mul_of_nonneg_right hL (sq_nonneg ⟪n,v⟫)]
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let b := hs.eigenvectorBasis hdim
  let d := hs.eigenvalues hdim
  have hd (i : Fin 3) : 0 ≤ d i := by
    have ha : A (b i) = d i • b i := hs.apply_eigenvectorBasis hdim i
    have hu := (hb (b i)).1
    rw [ha,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i,
      one_pow,mul_one,mul_one] at hu
    exact hl.le.trans hu
  let B : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v => WithLp.toLp 2 fun i => √(d i) * b.repr v i
      map_add' := by
        intro v w
        ext i
        change √(d i) * b.repr (v+w) i = √(d i) * b.repr v i + √(d i) * b.repr w i
        rw [map_add,PiLp.add_apply,mul_add]
      map_smul' := by
        intro r v
        ext i
        change √(d i) * b.repr (r • v) i = r * (√(d i) * b.repr v i)
        rw [map_smul,PiLp.smul_apply,smul_eq_mul,mul_left_comm] }
  have H (v w : E3) : ⟪B v,B w⟫ = ⟪A v,w⟫ := by
    rw [← b.repr.inner_map_map (A v) w,EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial,star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    change √(d i) * b.repr w i * (√(d i) * b.repr v i) =
      b.repr w i * b.repr (A v) i
    have ha : b.repr (A v) i = d i * b.repr v i := hs.eigenvectorBasis_apply_self_apply hdim v i
    rw [ha,mul_mul_mul_comm,← sq,Real.sq_sqrt (hd i)]
    ring
  refine ⟨B.toContinuousLinearMap,fun v w => (H v w).trans (he v w),fun v => ?_⟩
  have h := hb v
  rw [← H,real_inner_self_eq_norm_sq] at h
  exact h


/-- The first argument is tangent at the physical atom. The second
can come from a different sheet. This covers the mixed pairing. -/
theorem band_cube_metric_close {F : E3 → E3 → ℝ} {K : Set E3} {ε l L : ℝ}
    (hk : IsCompact K) (hε : 0 < ε) (hl : 0 < l) (hl' : l ≤ 1) (hL : 1 ≤ L)
    (hg : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ x ∈ K, ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hP : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n,v⟫ = 0 →
      l*‖v‖^2 ≤ joP F (x,n) v v ∧ joP F (x,n) v v ≤ L*‖v‖^2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ K, ∀ e : E3, ‖e‖ = 1 →
      ∃ B : E3 →L[ℝ] E3, (∀ v, l*‖v‖^2 ≤ ‖B v‖^2 ∧ ‖B v‖^2 ≤ L*‖v‖^2) ∧
        ∀ x ∈ K, ‖x-c‖ < δ → ∀ n : E3, ‖n‖ = 1 →
        (‖n-e‖ < δ ∨ ‖-n-e‖ < δ) →
        ∀ v w : E3, ⟪n,v⟫ = 0 →
          |⟪B v,B w⟫ - joP F (x,n) v w| ≤ ε*‖v‖*‖w‖ := by
  let U := K ×ˢ Metric.sphere (0:E3) 1
  have hc : ContinuousOn (joP F) U := by
    rintro ⟨x,n⟩ ⟨hx,hn⟩
    exact (joP_diff (hg x hx n (mem_sphere_zero_iff_norm.mp hn))).continuousAt.continuousWithinAt
  have hK : IsCompact U := hk.prod (isCompact_sphere (0:E3) 1)
  have huc : UniformContinuousOn (joP F) U := hK.uniformContinuousOn_of_continuous hc
  obtain ⟨a,ha,H⟩ := (Metric.uniformContinuousOn_iff (f := joP F) (s := U)).mp huc _ (half_pos hε)
  refine ⟨min a (ε/2),lt_min ha (half_pos hε),?_⟩
  intro c hc' e he
  obtain ⟨B,hB,hb⟩ := band_cube_metric he hl hl' hL (hg c hc' e he) (hh c hc') (hP c hc' e he)
  refine ⟨B,hb,?_⟩
  intro x hx hxc n hn hd v w hv
  obtain ⟨N,hN,hne,hv',hp⟩ : ∃ N : E3, ‖N‖ = 1 ∧ ‖N-e‖ < min a (ε/2) ∧ ⟪N,v⟫ = 0 ∧
      joP F (x,N) = joP F (x,n) := by
    rcases hd with h|h
    · exact ⟨n,hn,h,hv,rfl⟩
    exact ⟨-n,by rwa [norm_neg],h,by rw [inner_neg_left,hv,neg_zero],tube_hessian_even (hh x hx) n⟩
  have hu : (x,N) ∈ U := ⟨hx,mem_sphere_zero_iff_norm.mpr hN⟩
  have hu' : (c,e) ∈ U := ⟨hc',mem_sphere_zero_iff_norm.mpr he⟩
  have hdist : dist (x,N) (c,e) < a := by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt (lt_min_iff.mp hxc).1 (lt_min_iff.mp hne).1
  have ht := H _ hu _ hu' hdist
  rw [dist_comm,dist_eq_norm (joP F (c,e)) (joP F (x,N)),hp] at ht
  have ht' := ((joP F (c,e)-joP F (x,n)) v).le_of_opNorm_le
    ((joP F (c,e)-joP F (x,n)).le_of_opNorm_le ht.le v) w
  have ha' : |⟪e,v⟫| ≤ ε/2*‖v‖ := by
    have h := abs_real_inner_le_norm (N-e) v
    rw [inner_sub_left,hv',zero_sub,abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (lt_min_iff.mp hne).2.le (norm_nonneg _))
  have hb' := abs_real_inner_le_norm e w
  rw [he,one_mul] at hb'
  rw [hB,add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hu'' := mul_le_mul ha' hb' (abs_nonneg _) (mul_nonneg (half_pos hε).le (norm_nonneg _))
  change ‖joP F (c,e) v w - joP F (x,n) v w‖ ≤ _ at ht'
  rw [Real.norm_eq_abs] at ht'
  linarith only [ht',hu'']

end RemovableSingularityLean.Weights
