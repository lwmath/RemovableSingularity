/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JODerivative
public import RemovableSingularityLean.OneSidedCurvature.NHTraceGeometry
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contracted derivative of curvature

§2. Compute only the sum paired with the target normal.
The derivative of the shape need not satisfy a pointwise norm bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Space" => E3 × E3
local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ
local notation "Frame" => Fin 2 → E3

variable {F : E3 → E3 → ℝ} {x n m : E3} {e A : Frame} {C : Fin 2 → Frame} {M : ℝ}

/-- Differentiate along a coordinate curve at a point where the three
fields have derivatives. The derivatives of the geodesic frame and
the normal parts of the shape columns drop out by homogeneity. -/
theorem nh_shape_derivative (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v)
    {Z : ℝ → Space} {E S : ℝ → Frame} {d : Space}
    {U V : Fin 2 → ℝ} {W : Frame}
    (hz : Z 0 = (x,n)) (he : E 0 = e) (ha : S 0 = A)
    (hd : HasDerivAt Z d 0)
    (hu : ∀ j, HasDerivAt (fun t => E t j) (U j • n) 0)
    (hv : ∀ j, HasDerivAt (fun t => S t j) (W j + V j • n) 0)
    (hs : ∀ᶠ t in 𝓝 0, joCurvature F (Z t) (E t) (S t) = 0) :
    (∑ j, joP F (x,n) (e j) (W j)) =
      -D (joH F) (x,n) d - ∑ j, D (joP F) (x,n) d (e j) (A j) := by
  have hc := jo_curvature_deriv hg hz he ha hd hu hv
  have h := hc.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hs)
  have hp (v) := joP_radial hg hh v
  simp only [map_smul,smul_apply,map_add,smul_eq_mul,fun v => (hp v).1,fun v => (hp v).2,
    mul_zero,add_zero,Finset.sum_add_distrib] at h
  linarith only [h]

private theorem nh_shape_rotate (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hc : ∀ i j, ⟪n,C i j⟫ = 0)
    (hs : ∀ i j k, ⟪C i j,e k⟫ = ⟪C k i,e j⟫) (P : P₂) (m : E3) :
    (∑ i, ∑ j, P (e i) (e j) * ⟪m,C i j⟫) =
      ∑ k, ⟪m-n,e k⟫ * ∑ i, P (e i) (C k i) := by
  have hp (i j) : ⟪m,C i j⟫ = ∑ k, ⟪m-n,e k⟫ * ⟪C k i,e j⟫ := by
    have h := congrArg (fun w => ⟪m,w⟫) (jo_tangent_expansion hn he ht (hc i j))
    simp only [inner_sum,real_inner_smul_right] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sub_left,ht,sub_zero,hs,mul_comm]
  have hw (i k) : P (e i) (C k i) = ∑ j, ⟪C k i,e j⟫ * P (e i) (e j) := by
    conv_lhs => rw [← jo_tangent_expansion hn he ht (hc k i)]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [hp,hw,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _ |>.trans
    (mul_assoc _ _ _)

private theorem nh_shape_dir_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ M)
    (hM : 1 ≤ M) (he : Orthonormal ℝ e) (hA : ∀ i, ‖A i‖ ≤ M) (k : Fin 2) :
    let d := (e k,A k)
    |-D (joH F) (x,n) d - ∑ i, D (joP F) (x,n) d (e i) (A i)| ≤
      3 * (M*M) + 2*(M*M*M) := by
  intro d
  have h0 := zero_le_one.trans hM
  have hd : ‖d‖ ≤ M := by
    unfold d
    rw [Prod.norm_mk,he.1]
    exact max_le hM (hA k)
  refine (abs_sub ..).trans ?_
  rw [abs_neg]
  refine add_le_add ((joH_deriv_bound hg h₃ d).trans ?_) ?_
  · gcongr
  have hp (i) : |D (joP F) (x,n) d (e i) (A i)| ≤ M*M*M := by
    refine (joP_deriv_bound hg h₃ d _ _).trans ?_
    rw [he.1,mul_one]
    gcongr
    exact hA i
  rw [Fin.sum_univ_two,two_mul]
  exact (abs_add_le ..).trans (add_le_add (hp 0) (hp 1))

/-- The measured contraction uses the cyclic symmetry of the
covariant shape derivative and the two differentiated equations. -/
theorem nh_codazzi_bound (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ M)
    (hM : 1 ≤ M) (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hA : ∀ i, ‖A i‖ ≤ M) (hc : ∀ i j, ⟪n,C i j⟫ = 0)
    (hs : ∀ i j k, ⟪C i j,e k⟫ = ⟪C k i,e j⟫)
    (hd : ∀ k, (∑ i, joP F (x,n) (e i) (C k i)) =
      -D (joH F) (x,n) (e k,A k) - ∑ i, D (joP F) (x,n) (e k,A k) (e i) (A i))
    (m : E3) :
    |∑ i, ∑ j, joP F (x,n) (e i) (e j) * ⟪m,C i j⟫| ≤
      2 * (‖m-n‖ * (3*(M*M) + 2*(M*M*M))) := by
  rw [nh_shape_rotate hn he ht hc hs]
  have hb (k) : |⟪m-n,e k⟫ * ∑ i, joP F (x,n) (e i) (C k i)| ≤
      ‖m-n‖ * (3*(M*M) + 2*(M*M*M)) := by
    rw [abs_mul,hd]
    exact mul_le_mul (by simpa only [he.1,mul_one] using abs_real_inner_le_norm (m-n) (e k))
      (nh_shape_dir_bound hg h₃ hM he hA k) (abs_nonneg _) (norm_nonneg _)
  rw [Fin.sum_univ_two,two_mul]
  exact (abs_add_le ..).trans (add_le_add (hb 0) (hb 1))

end RemovableSingularityLean.OneSidedCurvature

/-!
## The principal contraction in the height equation

§2. The only occurrence of the derivative of the shape
is summed before its magnitude is estimated.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Frame" => Fin 2 → E3
local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {F : E3 → E3 → ℝ} {x n m g : E3} {e A B : Frame}
  {C : Fin 2 → Frame} {t M δ : ℝ} {T : E3 →L[ℝ] E3} {P : P₂}

private theorem nh_frame_contract (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hp : ∀ v, P v n = 0) (i : Fin 2) (v : E3) :
    (∑ j, P (e i) (e j) * ⟪v,e j⟫) = P (e i) v := by
  have hw : ⟪n,v-⟪n,v⟫ • n⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  have h := congrArg (P (e i)) (jo_tangent_expansion hn he ht hw)
  simp only [map_sum,map_smul,inner_sub_left,real_inner_smul_left,ht,mul_zero,sub_zero,
    smul_eq_mul,map_sub,hp] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h

private theorem nh_contract_square (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hp : ∀ v, P v n = 0)
    (ha : ∀ i, ⟪n,A i⟫ = 0) (hs : ∀ i j, ⟪A i,e j⟫ = ⟪A j,e i⟫) :
    (∑ i, ∑ j, P (e i) (e j) * ⟪A i,A j⟫) = ∑ i, P (A i) (A i) := by
  rw [← jo_trace_square hn he ht ha hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nh_frame_contract hn he ht hp]
  refine Finset.sum_congr rfl fun j _ => congrArg (P (e i) (e j) * ·) ?_
  rw [sum_inner]
  have h := congrArg (fun v => ⟪v,A j⟫) (jo_tangent_expansion hn he ht (ha i))
  simp only [sum_inner,real_inner_smul_left] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left,hs k j,real_inner_comm (A j) (e k)]

private theorem nh_contract_entries (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hp : ∀ v, P v n = 0)
    (ha : ∀ i, ⟪n,A i⟫ = 0) (hs : ∀ i j, ⟪A i,e j⟫ = ⟪A j,e i⟫)
    (a t : ℝ) (T : E3 →L[ℝ] E3) (B : Frame) (C : Fin 2 → Frame) (m : E3) :
    (∑ i, ∑ j, P (e i) (e j) * (a * nhTraceEntry e A B T t i j + t * ⟪m,C i j⟫)) =
      a * ((∑ i, P (e i) (B i + (T (e i) - A i))) + t*(∑ i, P (A i) (A i))) +
        t * (∑ i, ∑ j, P (e i) (e j) * ⟪m,C i j⟫) := by
  rw [← nh_contract_square hn he ht hp ha hs]
  conv_rhs =>
    arg 1
    arg 2
    arg 1
    enter [2,i]
    rw [← nh_frame_contract hn he ht hp]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold nhTraceEntry
  ring

private theorem nh_bound_entries {p w : Fin 2 → Fin 2 → ℝ} {L K : ℝ}
    (hp : ∀ i j, |p i j| ≤ L) (hw : ∀ i j, |w i j| ≤ K) :
    |∑ i, ∑ j, p i j * w i j| ≤ 4*L*K := by
  have hb (i j) : |p i j * w i j| ≤ L*K := by
    rw [abs_mul]
    exact mul_le_mul (hp i j) (hw i j) (abs_nonneg _) ((abs_nonneg _).trans (hp i j))
  simp only [Fin.sum_univ_two]
  exact ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (hb 0 0) (hb 0 1)))
    ((abs_add_le ..).trans (add_le_add (hb 1 0) (hb 1 1))))).trans (le_of_eq (by ring))

/-- The geometric remainder is controlled by the product of height
and shape difference plus a quadratic term. In particular there is no
norm of the full Hessian of the height on the right. -/
theorem nh_principal_error (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (v : E3) (r : ℝ), F x (r • v) = |r| * F x v)
    (h₂ : ‖D (D (Function.uncurry F)) (x,n)‖ ≤ M)
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ M)
    (hM : 1 ≤ M) (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (ha : ∀ i, ⟪n,A i⟫ = 0) (hs : ∀ i j, ⟪A i,e j⟫ = ⟪A j,e i⟫)
    (hA : ∀ i, ‖A i‖ ≤ M) (hT : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) (hT' : ‖T‖ ≤ M)
    (hδ : ∀ i, ‖T (e i) - A i‖ ≤ δ)
    (hc : ∀ i j, ⟪n,C i j⟫ = 0) (hcy : ∀ i j k, ⟪C i j,e k⟫ = ⟪C k i,e j⟫)
    (hd : ∀ k, (∑ i, joP F (x,n) (e i) (C k i)) =
      -D (joH F) (x,n) (e k,A k) - ∑ i, D (joP F) (x,n) (e k,A k) (e i) (A i))
    (h₀ : |t| ≤ 1) (h₁ : ‖g‖ ≤ M*|t|) (hα : 1/2 ≤ ⟪n,m⟫)
    (hm : ‖m-n‖ ≤ 16*M*|t|) (hα' : |1-⟪n,m⟫| ≤ 128*M^2*|t|^2)
    (hy : ∀ i j, ⟪T (nhLiftColumn n g e A t i),nhLiftColumn n g e A t j⟫ +
      ⟪m,nhSecondColumn n g e A B C t i j⟫ = 0) :
    let P := joP F (x,n)
    |(∑ i, P (e i) (B i + (T (e i) - A i))) + t*(∑ i, P (A i) (A i))| ≤
      (192*M^3+1440*M^4+2048*M^5)*|t|^2 + 32*M^2*|t| * δ := by
  intro P
  let R := (∑ i, P (e i) (B i + (T (e i) - A i))) + t*(∑ i, P (A i) (A i))
  let S := ∑ i, ∑ j, P (e i) (e j) * ⟪m,C i j⟫
  have hM₀ := zero_le_one.trans hM
  have hp (i j) : |P (e i) (e j)| ≤ M := by
    simpa only [he.1,mul_one] using joP_bound hg h₂ (e i) (e j)
  have heq := nh_bound_entries hp
    (fun i j => nh_entry_bound he hn ha hT h₀ h₁ hA hT' hδ hm hα' i j (hy i j))
  rw [nh_contract_entries hn he ht (fun v => (joP_radial hg hh v).2) ha hs] at heq
  have hS : |t*S| ≤ |t| * (2*((16*M*|t|)*(3*(M*M)+2*(M*M*M)))) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((nh_codazzi_bound hg h₃ hM hn he ht hA hc hcy hd m).trans ?_)
      (abs_nonneg _)
    gcongr
  have hR : 1/2 * |R| ≤ |⟪n,m⟫*R+t*S| + |t*S| := by
    refine (mul_le_mul_of_nonneg_right hα (abs_nonneg _)).trans ?_
    have h := abs_sub (⟪n,m⟫*R+t*S) (t*S)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (by linarith only [hα] : 0 ≤ ⟪n,m⟫)] at h
    exact h
  change |R| ≤ _
  change |⟪n,m⟫*R+t*S| ≤ _ at heq
  linarith only [hR,heq,hS]

end RemovableSingularityLean.OneSidedCurvature
