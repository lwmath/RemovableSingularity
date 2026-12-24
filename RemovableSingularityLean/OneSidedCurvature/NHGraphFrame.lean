/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapOrtho
public import RemovableSingularityLean.LocalGeometry.LogGapShape
public import RemovableSingularityLean.LocalGeometry.NHField
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An oriented frame for the normal height comparison

§2. The graph differential increases lengths,
so the inverse frame contracts covectors. A uniform derivative estimate
for the normal gives a uniform Frobenius bound for the shape matrix.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Frobenius

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "D" => fderiv ℝ
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem nh_shape_size {N : E → W} {j : E → E →ₗᵢ[ℝ] W}
    {e : E → E ≃L[ℝ] E} {x : E} {H : ℝ} (hH : 0 < H)
    (he : ∀ v, ‖(e x).symm v‖ ≤ ‖v‖) (hN : ∀ v, ‖D N x v‖ ≤ 2*H*‖v‖) :
    ‖gapShape N j e x‖ ≤ 4*H := by
  let A := gapShape N j e x
  have ha (k l : Fin 2) : |A k l| ≤ 2*H := by
    unfold A
    rw [gapShape_entry]
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [(j x).norm_map,(b).orthonormal.1 k,one_mul]
    exact (hN _).trans (mul_le_of_le_one_right (by positivity)
      ((he _).trans ((b).orthonormal.1 l).le))
  have hs (k l) := pow_le_pow_left₀ (abs_nonneg _) (ha k l) 2
  change ‖A‖ ≤ 4*H
  simp only [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.rpow_two,
    Fin.sum_univ_two,Real.norm_eq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hs 0 0,hs 0 1,hs 1 0,hs 1 1]⟩

/-- Use either sign for the graph normal. Construct the frame and
its inverse, including the actual columns of the normal derivative. -/
theorem nh_graph_frame {n : W} {i : E →ₗᵢ[ℝ] W} {u : E → ℝ} {a r H γ : ℝ}
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,i v⟫ = 0) (ha : |a| = 1) (hH : 0 < H)
    (hu : ∀ x ∈ ball 0 r, ContDiffAt ℝ 2 u x) :
    let V := ball (0 : E) r
    let P := fun x => graphNormalHorizontal (D u x)
    let d := fun x => graphNormalVertical (D u x)
    let X := fun x => i x + u x • n
    let N := fun x => a • (i (P x) + d x • n)
    (∀ x ∈ V, ContDiffAt ℝ 1 P x ∧ ContDiffAt ℝ 1 d x) →
    nhBound V γ H (D P) → nhBound V γ H (D d) →
    ContDiffOn ℝ 2 X V ∧ ContDiffOn ℝ 1 N V ∧ (∀ x ∈ V, ‖N x‖ = 1) ∧
    ∃ (j : E → E →ₗᵢ[ℝ] W) (e : E → E ≃L[ℝ] E),
      let A := gapShape N j e
      (∀ x ∈ V, ∀ v, ⟪N x,j x v⟫ = 0) ∧
      (∀ x ∈ V, HasFDerivAt X ((j x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x) ∧
      (∀ x ∈ V, HasFDerivAt N ((j x).toContinuousLinearMap.comp
        ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x) ∧
      (∀ v, ContinuousOn (fun x => j x v) V) ∧
      (∀ v, ContinuousOn (fun x => (e x).symm v) V) ∧
      ContinuousOn A V ∧ (∀ x ∈ V, ‖A x‖ ≤ 4*H) ∧
      ∀ x ∈ V, ‖(e x).symm.toContinuousLinearMap‖ ≤ 1 := by
  intro V P d X N hpd hp hd
  have hc : ContDiffOn ℝ 2 X V := isOpen_ball.contDiffOn_iff.mpr fun x hx =>
    i.toContinuousLinearMap.contDiff.contDiffAt.add ((hu x hx).smul contDiffAt_const)
  have hN : ContDiffOn ℝ 1 N V := isOpen_ball.contDiffOn_iff.mpr fun x hx =>
    (contDiffAt_const (c := a)).smul ((i.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (hpd x hx).1).add ((hpd x hx).2.smul (contDiffAt_const (c := n))))
  have hunit (x : E) : ‖N x‖ = 1 := by
    unfold N
    rw [norm_smul,Real.norm_eq_abs,ha,one_mul,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_add_sq_real,real_inner_smul_right,real_inner_comm n _,hi,
      i.norm_map,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,mul_zero,mul_zero,add_zero,one_pow]
    exact graphNormal_unit (D u x)
  have hdx (x) (hx : x ∈ V) (v) : D X x v = i v + D u x v • n := by
    have hu' := (hu x hx).differentiableAt (by decide)
    have h := i.toContinuousLinearMap.hasFDerivAt.fun_add (hu'.hasFDerivAt.smul_const n)
    exact DFunLike.congr_fun h.fderiv v
  have hinc (x) (hx : x ∈ V) (v) : ‖v‖ ≤ ‖D X x v‖ := by
    rw [hdx x hx,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,
      real_inner_smul_right,real_inner_comm n _,hi,i.norm_map,mul_zero,mul_zero,add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hinj (x) (hx : x ∈ V) : Function.Injective (D X x) := by
    intro v w hvw
    have h := hinc x hx (v-w)
    rw [map_sub,hvw,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  obtain ⟨j,e,hj,hjf,he⟩ := exists_gap_orthoframe isOpen_ball hc hinj
  have hj' (x) (hx : x ∈ V) (v) : D X x ((e x).symm v) = j x v := by
    rw [(hj x hx).fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hperp (x) (hx : x ∈ V) (v) : ⟪N x,j x v⟫ = 0 := by
    rw [← hj' x hx,hdx x hx]
    unfold N
    rw [real_inner_smul_left,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_comm n _,hi,real_inner_smul_left,hi,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,mul_zero,mul_zero,add_zero,zero_add,
      i.inner_map_map]
    exact mul_eq_zero_of_right _ (graphNormal_orthogonal _ _)
  have hinv (x) (hx : x ∈ V) (v) : ‖(e x).symm v‖ ≤ ‖v‖ := by
    simpa only [hj' x hx,(j x).norm_map] using hinc x hx ((e x).symm v)
  refine ⟨hc,hN,fun x _ => hunit x,j,e,hperp,hj,
    fun x hx => hasFDerivAt_gapShape
      ((hN.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)
      (Eventually.of_forall hunit) (hperp x hx) e,hjf,he,
    continuousOn_gapShape isOpen_ball hN hjf he,?_,?_⟩
  · intro x hx
    apply nh_shape_size hH (hinv x hx)
    intro v
    have h₁ := ((hpd x hx).1.differentiableAt one_ne_zero).hasFDerivAt
    have h₂ := ((hpd x hx).2.differentiableAt one_ne_zero).hasFDerivAt
    have h := ((i.toContinuousLinearMap.hasFDerivAt.comp x h₁).fun_add
      (h₂.smul_const n)).const_smul a
    change HasFDerivAt N _ x at h
    rw [h.fderiv]
    change ‖a • (i (D P x v) + D d x v • n)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,ha,one_mul]
    refine (norm_add_le ..).trans ?_
    rw [i.norm_map,norm_smul,hn,mul_one,two_mul,add_mul]
    exact add_le_add ((D P x).le_of_opNorm_le (hp.1 x hx) v)
      ((D d x).le_of_opNorm_le (hd.1 x hx) v)
  · intro x hx
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact hinv x hx v

end RemovableSingularityLean.OneSidedCurvature
