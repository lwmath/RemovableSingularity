/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.GCongr

/-!
# First-order expansion of the target normal

§2. The target normal is taken in the hemisphere of the
base normal. Orthogonality to the two target columns controls its
tangential part. Unit length controls the remaining component.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace

variable {n m g : E3} {e A : Fin 2 → E3} {M t : ℝ}

private theorem nh_normal_components (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (ha : 0 ≤ ⟪n,m⟫) :
    ⟪n,m⟫ ≤ 1 ∧ |1 - ⟪n,m⟫| = ‖m-n‖ ^ 2 / 2 ∧ |1 - ⟪n,m⟫| ≤ 3/4 * ‖m-n‖ := by
  have he : ‖m-n‖ ^ 2 = 2 * (1 - ⟪n,m⟫) := by
    rw [norm_sub_sq_real,hn,hm,real_inner_comm n m]
    ring
  have hu : ⟪n,m⟫ ≤ 1 := by linarith only [he,sq_nonneg ‖m-n‖]
  have hr : ‖m-n‖ ≤ 3/2 := by nlinarith only [he,ha]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact ⟨hu,by linarith only [he],by nlinarith only [he,hr,norm_nonneg (m-n)]⟩

private theorem nh_frame_size (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (v : E3) (b : ℝ) (hv : ∀ i, |⟪v,e i⟫| ≤ b) :
    ‖v‖ ≤ |⟪n,v⟫| + 2*b := by
  have hw : ⟪n,v-⟪n,v⟫ • n⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  have hex := jo_tangent_expansion hn he ht hw
  simp only [inner_sub_left,real_inner_smul_left,ht,mul_zero,sub_zero] at hex
  calc
    ‖v‖ = ‖⟪n,v⟫ • n + ∑ i, ⟪v,e i⟫ • e i‖ := by rw [hex,add_sub_cancel]
    _ ≤ _ := by
      rw [Fin.sum_univ_two]
      refine (norm_add_le ..).trans (add_le_add ?_ ((norm_add_le ..).trans ?_))
      · rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
      · simp only [norm_smul,he.1,mul_one,Real.norm_eq_abs,two_mul]
        exact add_le_add (hv 0) (hv 1)

/-- First derivative of the normal lift, written in the fixed ambient
space. The scalar t may have either sign. -/
@[expose] noncomputable def nhLiftColumn (n g : E3) (e A : Fin 2 → E3) (t : ℝ)
    (i : Fin 2) : E3 :=
  e i + (t • A i + ⟪g,e i⟫ • n)

/-- An explicit quadratic expansion. No derivative of the target
normal is needed to obtain the linear term in the slope. -/
theorem nh_normal_error (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (ha : 0 ≤ ⟪n,m⟫)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hA : ∀ i, ⟪n,A i⟫ = 0) (hM : ∀ i, ‖A i‖ ≤ M)
    (hg : ⟪n,g⟫ = 0) (hs : ‖g‖ ≤ M * |t|) (hsmall : 16*M*|t| ≤ 1)
    (hy : ∀ i, ⟪m,nhLiftColumn n g e A t i⟫ = 0) :
    1/2 ≤ ⟪n,m⟫ ∧ ‖m-n‖ ≤ 16*M*|t| ∧ |1-⟪n,m⟫| ≤ 128*M^2*|t|^2 ∧
      ‖m-n+g‖ ≤ 192*M^2*|t|^2 := by
  obtain ⟨hu,heq,hr⟩ := nh_normal_components hn hm ha
  have h0 := (norm_nonneg _).trans (hM 0)
  have heq' (i) : ⟪m,e i⟫ = -(t * ⟪m,A i⟫ + ⟪g,e i⟫ * ⟪n,m⟫) := by
    have h := hy i
    rw [nhLiftColumn,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm n m] at h
    exact eq_neg_of_add_eq_zero_left h
  have hgi (i) : |⟪g,e i⟫| ≤ M*|t| := by
    simpa only [he.1,mul_one] using (abs_real_inner_le_norm g (e i)).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have hm' : ‖m-n‖ ≤ |1-⟪n,m⟫| + 2*(2*M*|t|) := by
    have hex : |⟪n,m-n⟫| = |1-⟪n,m⟫| := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hn,one_pow,abs_sub_comm]
    rw [← hex]
    refine nh_frame_size hn he ht _ _ fun i => ?_
    have hb : |⟪m,A i⟫| ≤ M := by
      simpa only [hm,one_mul] using (abs_real_inner_le_norm m (A i)).trans
        (mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _))
    rw [inner_sub_left,ht,sub_zero,heq',abs_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha]
    calc
      _ ≤ |t| * M + M*|t| * 1 := add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul (hgi i) hu ha (by positivity))
      _ = _ := by ring
  have hm₁ : ‖m-n‖ ≤ 16*M*|t| := by linarith only [hm',hr]
  have hm₂ := pow_le_pow_left₀ (norm_nonneg _) hm₁ 2
  have ha₁ : 1/2 ≤ ⟪n,m⟫ := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hm₁.trans hsmall) 2
    linarith only [heq,h₁,le_abs_self (1-⟪n,m⟫)]
  have ha₂ : |1-⟪n,m⟫| ≤ 128*M^2*|t|^2 := by linarith only [hm₂,heq]
  refine ⟨ha₁,hm₁,ha₂,?_⟩
  have hq : |⟪n,m-n+g⟫| ≤ 128*M^2*|t|^2 := by
    rw [inner_add_right,hg,add_zero,inner_sub_right,real_inner_self_eq_norm_sq,
      hn,one_pow,abs_sub_comm]
    exact ha₂
  refine (nh_frame_size hn he ht _ (32*M^2*|t|^2) ?_).trans (by linarith only [hq])
  intro i
  have he' : ⟪m-n+g,e i⟫ = ⟪g,e i⟫ * (1-⟪n,m⟫) - t * ⟪m-n,A i⟫ := by
    rw [inner_add_left,inner_sub_left,ht,sub_zero,heq',inner_sub_left,hA]
    ring
  have hra : |1-⟪n,m⟫| ≤ 16*M*|t| := by linarith only [hr,hm₁,norm_nonneg (m-n)]
  have hb := (abs_real_inner_le_norm (m-n) (A i)).trans
    (mul_le_mul hm₁ (hM i) (norm_nonneg _) (by positivity))
  rw [he']
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (M*|t|)*(16*M*|t|) + |t| * ((16*M*|t|)*M) :=
      add_le_add (mul_le_mul (hgi i) hra (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    _ = _ := by ring

end RemovableSingularityLean.OneSidedCurvature

/-!
## Second derivatives of the normal lift

§2. Differentiate target orthogonality at a point in
geodesic coordinates. Keep the term with the derivative of the shape
separate. It is controlled only after summing against the Hessian.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Frame" => Fin 2 → E3
variable {n m g : E3} {e A B : Frame} {C : Fin 2 → Frame} {t M δ : ℝ} {T : E3 →L[ℝ] E3}

/-- Derivative of the jth lifted tangent along the ith base direction.
The fields B and C are the covariant derivatives of the slope and shape. -/
@[expose] noncomputable def nhSecondColumn (n g : E3) (e A B : Frame)
    (C : Fin 2 → Frame) (t : ℝ) (i j : Fin 2) : E3 :=
  (-⟪A i,e j⟫) • n + (⟪g,e i⟫ • A j + t • (C i j - ⟪A i,A j⟫ • n) +
    (⟪B i,e j⟫ • n + ⟪g,e j⟫ • A i))

/-- Differentiate the two fields in target orthogonality. The
calculation only needs the listed directional derivatives at zero. -/
theorem nh_lift_orthogonal {i j : Fin 2}
    {E S N W : ℝ → E3} {u p : ℝ → ℝ}
    (he : E 0 = e j) (hs : S 0 = A j) (hn : N 0 = n) (hm : W 0 = m)
    (hu : u 0 = t) (hp : p 0 = ⟪g,e j⟫)
    (hE : HasDerivAt E ((-⟪A i,e j⟫) • n) 0)
    (hS : HasDerivAt S (C i j - ⟪A i,A j⟫ • n) 0)
    (hN : HasDerivAt N (A i) 0)
    (hW : HasDerivAt W (T (nhLiftColumn n g e A t i)) 0)
    (hU : HasDerivAt u ⟪g,e i⟫ 0) (hP : HasDerivAt p ⟪B i,e j⟫ 0)
    (ht : ∀ᶠ s in 𝓝 0, ⟪W s,E s + (u s • S s + p s • N s)⟫ = 0) :
    ⟪T (nhLiftColumn n g e A t i),nhLiftColumn n g e A t j⟫ +
      ⟪m,nhSecondColumn n g e A B C t i j⟫ = 0 := by
  have h₁ := hU.fun_smul hS
  have h₂ := hP.fun_smul hN
  rw [hu,hs,add_comm] at h₁
  rw [hp,hn,add_comm] at h₂
  have hd := hW.inner ℝ (hE.fun_add (h₁.fun_add h₂))
  have hz := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ht)
  rw [add_comm] at hz
  simpa only [nhSecondColumn,nhLiftColumn,he,hs,hn,hm,hu,hp] using hz

/-- Entries whose contraction is the principal remainder. -/
@[expose] noncomputable def nhTraceEntry (e A B : Frame) (T : E3 →L[ℝ] E3)
    (t : ℝ) (i j : Fin 2) : ℝ :=
  ⟪B i + (T (e i) - A i),e j⟫ + t * ⟪A i,A j⟫

private theorem nh_entry_identity (hA : ∀ i, ⟪n,A i⟫ = 0)
    (hT : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) (i j : Fin 2)
    (hy : ⟪T (nhLiftColumn n g e A t i),nhLiftColumn n g e A t j⟫ +
      ⟪m,nhSecondColumn n g e A B C t i j⟫ = 0) :
    let u := fun k => t • A k + ⟪g,e k⟫ • n
    let Δ := fun k => T (e k) - A k
    ⟪n,m⟫ * nhTraceEntry e A B T t i j + t * ⟪m,C i j⟫ =
      (⟪n,m⟫-1) * (⟪T (e i),e j⟫ + 2*t*⟪A i,A j⟫) -
      ⟪Δ i,u j⟫ - ⟪Δ j,u i⟫ - ⟪T (u i),u j⟫ -
      ⟪g,e i⟫ * ⟪m-n,A j⟫ - ⟪g,e j⟫ * ⟪m-n,A i⟫ := by
  intro u Δ
  have hd (k l) : ⟪T (e k),u l⟫ = ⟪Δ k,u l⟫ + t*⟪A k,A l⟫ := by
    have hu : ⟪A k,u l⟫ = t * ⟪A k,A l⟫ := by
      unfold u
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_comm n (A k),hA,mul_zero,add_zero]
    unfold Δ
    rw [inner_sub_left,hu,sub_add_cancel]
  change ⟪T (e i + u i),e j + u j⟫ + _ = 0 at hy
  rw [map_add,inner_add_left,inner_add_right (T (e i)) (e j) (u j),
    inner_add_right (T (u i)) (e j) (u j),hT (u i) (e j),
    real_inner_comm (T (e j)) (u i),hd i j,hd j i,real_inner_comm (A i) (A j)] at hy
  simp only [nhSecondColumn,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_comm n m] at hy
  rw [nhTraceEntry,inner_add_left,inner_sub_left,inner_sub_left m n (A j),hA,
    inner_sub_left m n (A i),hA]
  linarith only [hy]

private theorem nh_abs_errors (a b c d e f : ℝ) :
    |a-b-c-d-e-f| ≤ |a|+|b|+|c|+|d|+|e|+|f| := by
  linarith only [le_abs_self (a-b-c-d-e-f),abs_sub (a-b-c-d-e) f,
    abs_sub (a-b-c-d) e,abs_sub (a-b-c) d,abs_sub (a-b) c,abs_sub a b]

/-- Every pointwise remainder except the derivative of the shape is
quadratic or contains the product of height and shape difference. -/
theorem nh_entry_bound (he : Orthonormal ℝ e) (hn : ‖n‖ = 1)
    (hA : ∀ i, ⟪n,A i⟫ = 0) (hT : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫)
    (hs : |t| ≤ 1) (hg : ‖g‖ ≤ M*|t|) (hM : ∀ i, ‖A i‖ ≤ M)
    (hM' : ‖T‖ ≤ M) (hδ : ∀ i, ‖T (e i) - A i‖ ≤ δ)
    (hm : ‖m-n‖ ≤ 16*M*|t|) (ha : |1-⟪n,m⟫| ≤ 128*M^2*|t|^2)
    (i j : Fin 2) (hy : ⟪T (nhLiftColumn n g e A t i),nhLiftColumn n g e A t j⟫ +
      ⟪m,nhSecondColumn n g e A B C t i j⟫ = 0) :
    |⟪n,m⟫ * nhTraceEntry e A B T t i j + t * ⟪m,C i j⟫| ≤
      (164*M^3+256*M^4)*|t|^2 + 4*M*|t| * δ := by
  let u := fun k => t • A k + ⟪g,e k⟫ • n
  let Δ := fun k => T (e k) - A k
  have h0 := (norm_nonneg _).trans hM'
  have hδ₀ := (norm_nonneg _).trans (hδ 0)
  have hgi (k) : |⟪g,e k⟫| ≤ M*|t| := by
    simpa only [he.1,mul_one] using (abs_real_inner_le_norm g (e k)).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hu (k) : ‖u k‖ ≤ 2*M*|t| := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hn,mul_one]
    linarith only [mul_le_mul_of_nonneg_left (hM k) (abs_nonneg t),hgi k]
  have hδu (k l) : |⟪Δ k,u l⟫| ≤ δ * (2*M*|t|) :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul (hδ k) (hu l) (norm_nonneg _) hδ₀)
  have htu : |⟪T (u i),u j⟫| ≤ (M*(2*M*|t|))*(2*M*|t|) :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul
      ((T.le_of_opNorm_le hM' _).trans (mul_le_mul_of_nonneg_left (hu i) h0))
      (hu j) (norm_nonneg _) (by positivity))
  have hga (k l) : |⟪g,e k⟫ * ⟪m-n,A l⟫| ≤ M*|t| * ((16*M*|t|)*M) := by
    rw [abs_mul]
    exact mul_le_mul (hgi k) ((abs_real_inner_le_norm ..).trans
      (mul_le_mul hm (hM l) (norm_nonneg _) (by positivity))) (abs_nonneg _) (by positivity)
  have ht : |⟪T (e i),e j⟫| ≤ M := by
    simpa only [he.1,mul_one] using (abs_real_inner_le_norm (T (e i)) (e j)).trans
      (mul_le_mul_of_nonneg_right (T.le_of_opNorm_le hM' _) (norm_nonneg _))
  have hmain : |⟪T (e i),e j⟫ + 2*t*⟪A i,A j⟫| ≤ M+2*(M*M) := by
    refine (abs_add_le ..).trans (add_le_add ht ?_)
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hs)
      ((abs_real_inner_le_norm ..).trans (mul_le_mul (hM i) (hM j) (norm_nonneg _) h0))
      (abs_nonneg _) (by norm_num)
  rw [nh_entry_identity hA hT i j hy]
  refine (nh_abs_errors ..).trans ?_
  rw [abs_mul,abs_sub_comm ⟪n,m⟫ 1]
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul ha hmain (abs_nonneg _) (by positivity)) (hδu i j))
    (hδu j i)) htu) (hga i j)) (hga j i)).trans ?_
  exact le_of_eq (by ring)

end RemovableSingularityLean.OneSidedCurvature

/-!
## Codazzi symmetry in coordinates at a point

§2. Differentiate the two orthogonality identities,
using coordinates geodesic at the point. The tangent components of
the shape derivative are the negative normal components of the
third derivatives of the parameterization.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Filter Topology
open scoped RealInnerProductSpace

/-- At each point of differentiability, only the normal component
of the third chart derivative enters the cyclic symmetry. -/
theorem nh_shape_jet {n a b e c q : E3} {N S E H : ℝ → E3}
    (hn : ‖n‖ = 1) (ha : ⟪n,a⟫ = 0) (hb : ⟪n,b⟫ = 0) (he : ⟪n,e⟫ = 0)
    (hN : N 0 = n) (hS : S 0 = b) (hE : E 0 = e) (hH : H 0 = -⟪b,e⟫ • n)
    (hdN : HasDerivAt N a 0) (hdS : HasDerivAt S (c - ⟪a,b⟫ • n) 0)
    (hdE : HasDerivAt E (-⟪a,e⟫ • n) 0) (hdH : HasDerivAt H q 0)
    (ht : ∀ᶠ s in 𝓝 0, ⟪N s,S s⟫ = 0)
    (hu : ∀ᶠ s in 𝓝 0, ⟪S s,E s⟫ + ⟪N s,H s⟫ = 0) :
    ⟪n,c⟫ = 0 ∧ ⟪c,e⟫ = -⟪n,q⟫ := by
  have h₁ := (hdN.inner ℝ hdS).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ht)
  have h₂ := ((hdS.inner ℝ hdE).fun_add (hdN.inner ℝ hdH)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hu)
  rw [hN,hS,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hn,one_pow,mul_one] at h₁
  rw [hS,hE,hN,hH,real_inner_smul_right,real_inner_comm n b,hb,inner_sub_left,
    real_inner_smul_left,he,real_inner_smul_right,real_inner_comm n a,ha] at h₂
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

end RemovableSingularityLean.OneSidedCurvature
