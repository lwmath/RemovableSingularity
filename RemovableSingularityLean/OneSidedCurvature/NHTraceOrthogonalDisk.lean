/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceStationaryDisk
public import RemovableSingularityLean.OneSidedCurvature.NHTraceGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The covariant form of differentiated target orthogonality

§2. The frame terms cancel after subtracting the original
two orthogonality identities multiplied by the connection coefficients.
This calculation is valid for weak derivative representatives.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Frame" => Fin 2 → E3
local notation "D" => fderiv ℝ
variable {r R : ℝ} {p : ℝ≥0∞}
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r
local notation "μ" => volume.restrict U

variable {N X : Plane → E3} {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane}

private theorem nh_lift_slots (A L Γ : Mat) (hΓ : ∀ k l, Γ k l = -Γ l k)
    (u w q : Fin 2 → ℝ) (t a c d : ℝ) (i j : Fin 2)
    (ho : ∀ k, u k + (t * (∑ l, A k l * u l) + q k * a) = 0)
    (h : w j + ((∑ k, Γ j k * u k) - A i j * a) +
      (a * d + (c + (∑ k, A i k * u k)) * q j +
      ∑ k, (t * u k * L j k +
        (q i * u k + t * (w k + ((∑ l, Γ k l * u l) - A i k * a))) * A j k)) = 0) :
    w j + (t * (∑ k, A j k * w k) + q j * c) +
      (-A i j * a + (q i * (∑ k, A j k * u k) +
        t * ((∑ k, (L - Γ * A - A * Γ.transpose) j k * u k) -
          (∑ k, A i k * A j k) * a) +
        ((d - (∑ k, Γ j k * q k)) * a + q j * (∑ k, A i k * u k)))) = 0 := by
  have hz (k) : Γ k k = 0 := by linarith only [hΓ k k]
  have h₀ := ho 0
  have h₁ := ho 1
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
    hz,hΓ 1 0] at h h₀ h₁ ⊢
  linear_combination h - Γ j 0 * h₀ - Γ j 1 * h₁

private theorem nh_expand_shape {e A : Frame} {n : E3} (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) (ha : ∀ i, ⟪n,A i⟫ = 0)
    (m : E3) (i : Fin 2) :
    ⟪m,A i⟫ = ∑ k, ⟪A i,e k⟫ * ⟪m,e k⟫ := by
  conv_lhs => rw [← jo_tangent_expansion hn he ht (ha i)]
  simp only [inner_sum,real_inner_smul_right]

private theorem nh_expand_pair {e A : Frame} {n : E3} (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) (ha : ∀ i, ⟪n,A i⟫ = 0)
    (i j : Fin 2) :
    ⟪A i,A j⟫ = ∑ k, ⟪A i,e k⟫ * ⟪A j,e k⟫ := by
  rw [nh_expand_shape hn he ht ha]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem nh_lift_columns {x : Plane} {m w g : E3} {t : ℝ} {dA : Fin 2 → Mat}
    {dp : Fin 2 → Fin 2 → ℝ}
    (hn : ‖N x‖ = 1) (hN : DifferentiableAt ℝ N x)
    (hd : ∀ i, DifferentiableAt ℝ (E i) x)
    (he : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,E i y⟫ = 0)
    (Q : E3 →L[ℝ] Plane) (ha : ∀ i, ⟪N x,D N x (Q (E i x))⟫ = 0)
    (i j : Fin 2) :
    let n := N x
    let e := fun l => E l x
    let V := fun l => D N x (Q (E l x))
    let v := Q (E i x)
    let A := higherChartShape Q N E x
    let q := fun l => ⟪g,E l x⟫
    let B := nhHessianColumn Q E x q dp
    let C := nhShapeColumn Q E x A dA
    (∀ k, ⟪m,nhLiftColumn n g e V t k⟫ = 0) →
    ⟪w,e j⟫ + ⟪m,D (E j) x v⟫ +
      (⟪m,n⟫ * (∑ k, (b).repr v k * dp k j) + (⟪w,n⟫ + ⟪m,V i⟫) * q j +
      ∑ k, (t * ⟪m,e k⟫ * (∑ l, (b).repr v l * dA l j k) +
        (q i * ⟪m,e k⟫ + t * (⟪w,e k⟫ + ⟪m,D (E k) x v⟫)) * A j k)) = 0 →
    ⟪w,nhLiftColumn n g e V t j⟫ + ⟪m,nhSecondColumn n g e V B C t i j⟫ = 0 := by
  intro n e V v A q B C ho h
  let L : Mat := ∑ k, ((b).repr v k) • dA k
  let Γ := higherConnection E x v
  have hΓ := higher_connection_skew hd he v
  have hm (r : E3) (k) : ⟪r,V k⟫ = ∑ l, A k l * ⟪r,e l⟫ :=
    nh_expand_shape hn he.self_of_nhds ht.self_of_nhds ha r k
  have hv : ⟪V i,V j⟫ = ∑ k, A i k * A j k :=
    nh_expand_pair hn he.self_of_nhds ht.self_of_nhds ha i j
  have hE (k) : ⟪m,D (E k) x v⟫ = (∑ l, Γ k l * ⟪m,e l⟫) - A i k * ⟪m,n⟫ := by
    rw [higher_frame_split hn hN hd he.self_of_nhds ht]
    simp only [inner_sub_right,inner_sum,real_inner_smul_right]
    rfl
  have hA (k l) : ⟪V k,e l⟫ = A k l := rfl
  have hq (k) : ⟪g,e k⟫ = q k := rfl
  have hB : ⟪B i,e j⟫ = (∑ k, (b).repr v k * dp k j) - ∑ l, Γ j l * q l :=
    nh_hessian_paired he.self_of_nhds Q q dp i j
  have hC : ⟪m,C i j⟫ = ∑ k, (L - Γ*A - A*Γ.transpose) j k * ⟪m,e k⟫ := by
    simp only [C,nhShapeColumn,inner_sum,real_inner_smul_right]
    rfl
  have hL (k) : (∑ l, (b).repr v l * dA l j k) = L j k := by
    simp only [L,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [nhLiftColumn,inner_add_right,real_inner_smul_right,hm,hq] at ho
  simp only [hE,hm,hL] at h
  simp only [nhLiftColumn,nhSecondColumn,inner_add_right,inner_sub_right,real_inner_smul_right,
    hv,hA,hq,hB,hC,hm]
  exact nh_lift_slots A L Γ hΓ (fun k => ⟪m,e k⟫) (fun k => ⟪w,e k⟫)
    q t ⟪m,n⟫ ⟪w,n⟫ _ i j ho h

end RemovableSingularityLean.OneSidedCurvature

/-!
## Weak differentiation of target orthogonality

§2. Differentiate the two scalar orthogonality identities
in the graph coordinates. The pulled back target normal is C¹ and the
second derivatives of the normal and height enter only weakly.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Frame" => Fin 2 → E3
local notation "D" => fderiv ℝ
variable {r R : ℝ} {p : ℝ≥0∞}
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r
local notation "μ" => volume.restrict U

variable {N X : Plane → E3} {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane}

open ContinuousLinearMap

variable {t : Plane → ℝ} {M g : Plane → E3}
  {dA : Plane → Fin 2 → Mat} {dp : Plane → Fin 2 → Fin 2 → ℝ}

private theorem nh_pair_deriv {x v : Plane} {M E : Plane → E3}
    (hM : DifferentiableAt ℝ M x) (hE : DifferentiableAt ℝ E x) :
    D (fun y => ⟪M y,E y⟫) x v = ⟪D M x v,E x⟫ + ⟪M x,D E x v⟫ := by
  rw [fderiv_inner_apply ℝ hM hE]
  ring

private theorem nh_pair_scale_deriv {x v : Plane} {M E : Plane → E3}
    (hM : DifferentiableAt ℝ M x) (hE : DifferentiableAt ℝ E x)
    (ht : DifferentiableAt ℝ t x) :
    D (fun y => t y * ⟪M y,E y⟫) x v =
      D t x v * ⟪M x,E x⟫ + t x * (⟪D M x v,E x⟫ + ⟪M x,D E x v⟫) := by
  rw [fderiv_fun_mul ht (hM.inner ℝ hE)]
  simp only [add_apply,smul_apply,smul_eq_mul,nh_pair_deriv hM hE]
  ring

private theorem nh_lift_start {x : Plane}
    (hn : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1) (hN : DifferentiableAt ℝ N x)
    (he : Orthonormal ℝ (fun i => E i x)) (ht : ∀ i, ⟪N x,E i x⟫ = 0)
    (hu : ∀ i, D t x (Q (E i x)) = ⟪g x,E i x⟫) (j : Fin 2)
    (ho : ⟪M x,nhLiftColumn (N x) (g x) (fun i => E i x)
      (fun i => D N x (Q (E i x))) (t x) j⟫ = 0) :
    ⟪M x,E j x⟫ + (⟪M x,N x⟫ * D t x (Q (E j x)) +
      ∑ k, t x * ⟪M x,E k x⟫ * higherChartShape Q N E x j k) = 0 := by
  rw [nhLiftColumn,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,← jo_tangent_expansion hn.self_of_nhds he ht
      (jo_normal_tangent hN hn (Q (E j x))),inner_sum,Finset.mul_sum] at ho
  rw [hu,add_comm (⟪M x,N x⟫ * _)]
  refine Eq.trans ?_ ho
  refine congrArg (⟪M x,E j x⟫ + ·) (congrArg₂ (· + ·) ?_ (mul_comm ..))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right,higherChartShape,Matrix.of_apply]
  ring

/-- Almost everywhere the derivative of the target normal paired with
the lifted tangent is minus the normal part of the second column. -/
theorem nh_trace_lift_disk (hr : r < R) (hp : 1 ≤ p)
    (hN : ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 N x)
    (hE : ∀ i, ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 (E i) x)
    (hn : ∀ x ∈ ball 0 R, ‖N x‖ = 1)
    (he : ∀ x ∈ ball 0 R, Orthonormal ℝ (fun i => E i x))
    (ht : ∀ x ∈ ball 0 R, ∀ i, ⟪N x,E i x⟫ = 0)
    (hM : ∀ x ∈ K, ContDiffAt ℝ 1 M x)
    (hU : ∀ x ∈ K, ContDiffAt ℝ 1 t x)
    (hA : ∀ i j k, nhWeakDisk r p (b k) (fun x => higherChartShape Q N E x i j)
      (fun x => dA x k i j))
    (hP : ∀ j k, nhWeakDisk r p (b k) (fun x => D t x (Q (E j x))) (fun x => dp x k j))
    (hG : ∀ x ∈ U, ∀ j, D t x (Q (E j x)) = ⟪g x,E j x⟫)
    (ho : ∀ x ∈ U, ∀ j, ⟪M x,nhLiftColumn (N x) (g x) (fun i => E i x)
      (fun i => D N x (Q (E i x))) (t x) j⟫ = 0) :
    ∀ᵐ x ∂μ, ∀ i j,
      let e := fun l => E l x
      let V := fun l => D N x (Q (E l x))
      let B := nhHessianColumn Q E x (fun l => ⟪g x,E l x⟫) (dp x)
      let C := nhShapeColumn Q E x (higherChartShape Q N E x) (dA x)
      ⟪D M x (Q (E i x)),nhLiftColumn (N x) (g x) e V (t x) j⟫ +
        ⟪M x,nhSecondColumn (N x) (g x) e V B C (t x) i j⟫ = 0 := by
  let a : Option (Fin 2) → Plane → ℝ
    | none => fun x => ⟪M x,N x⟫
    | some k => fun x => t x * ⟪M x,E k x⟫
  let u (j : Fin 2) : Option (Fin 2) → Plane → ℝ
    | none => fun x => D t x (Q (E j x))
    | some k => fun x => higherChartShape Q N E x j k
  let du (j : Fin 2) : Option (Fin 2) → Fin 2 → Plane → ℝ
    | none => fun l x => dp x l j
    | some k => fun l x => dA x l j k
  let f := fun j x => ⟪M x,E j x⟫
  have hsub : K ⊆ ball 0 R := closedBall_subset_ball hr
  have ha (k) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (a k) x := by
    cases k with
    | none => exact (hM x hx).inner ℝ (hN x (hsub hx))
    | some k => exact (hU x hx).mul ((hM x hx).inner ℝ (hE k x (hsub hx)))
  have hb (j x) (hx : x ∈ K) : ContDiffAt ℝ 1 (f j) x :=
    (hM x hx).inner ℝ (hE j x (hsub hx))
  have hw (j k l) : nhWeakDisk r p (b l) (u j k) (du j k l) := by
    cases k with
    | none => exact hP j l
    | some k => exact hA j k l
  have hz (j x) (hx : x ∈ U) : f j x + ∑ k, a k x * u j k x = 0 := by
    have hu := ball_subset_ball hr.le hx
    rw [Fintype.sum_option]
    exact nh_lift_start (eventually_of_mem (isOpen_ball.mem_nhds hu) hn)
      ((hN x hu).differentiableAt one_ne_zero) (he x hu) (ht x hu) (hG x hx) j (ho x hx j)
  have hd (j) := nh_trace_product hp (hw j) ha (hb j) (hz j)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_all_iff.mpr hd] with x hx h
  intro i j e V B C
  have hu := ball_subset_ball hr.le hx
  have hxK := ball_subset_closedBall hx
  have hN' := (hN x hu).differentiableAt one_ne_zero
  have hE' (k) := (hE k x hu).differentiableAt one_ne_zero
  have hM' := (hM x hxK).differentiableAt one_ne_zero
  have ht' := (hU x hxK).differentiableAt one_ne_zero
  have h₀ := isOpen_ball.mem_nhds hu
  have hV (k) := jo_normal_tangent hN' (eventually_of_mem h₀ hn) (Q (E k x))
  refine nh_lift_columns (dA := dA x) (dp := dp x) (hn x hu) hN' hE'
    (eventually_of_mem h₀ he) (eventually_of_mem h₀ ht) Q hV i j (ho x hx) ?_
  have h' := h j (Q (E i x))
  simp only [Fintype.sum_option,a,u,du,f,nh_pair_deriv hM' hN',
    fun k => nh_pair_deriv (v := Q (E i x)) hM' (hE' k),
    fun k => nh_pair_scale_deriv (v := Q (E i x)) hM' (hE' k) ht',
    hG x hx] at h'
  exact h'

end RemovableSingularityLean.OneSidedCurvature
