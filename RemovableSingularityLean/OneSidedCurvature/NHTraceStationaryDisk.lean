/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceCodazziDisk
public import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weak derivative of the base stationary equation

§2. Differentiate the four shape components against the
moving coefficients P in an arbitrary C¹ orthonormal frame. The two
connection terms in the derivative of P cancel those in the derivative
of the shape.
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

open ContinuousLinearMap

variable {F : E3 → E3 → ℝ} {dA : Plane → Fin 2 → Mat}
local notation "Z" => (fun y => (X y,N y))
local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ

private theorem nh_slots (A P dA dP Γ : Mat) (hs : ∀ i j, Γ i j = -Γ j i) :
    (∑ i, ∑ j, (P i j * dA i j +
      (dP i j + (Γ * P) i j + (P * Γ.transpose) i j) * A i j)) =
      (∑ i, ∑ j, P i j * (dA - Γ*A - A*Γ.transpose) i j) +
      (∑ i, ∑ j, dP i j * A i j) := by
  have hz (i) : Γ i i = 0 := by linarith only [hs i i]
  simp only [Fin.sum_univ_two,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,
    hz,hs 1 0]
  ring

private theorem nh_column_contract {x : Plane} {N : Plane → E3}
    (hn : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1) (hN : DifferentiableAt ℝ N x)
    (he : Orthonormal ℝ (fun i => E i x)) (ht : ∀ i, ⟪N x,E i x⟫ = 0)
    (Q : E3 →L[ℝ] Plane) (P : P₂) :
    (∑ i, ∑ j, P (E i x) (E j x) * higherChartShape Q N E x i j) =
      ∑ i, P (E i x) (D N x (Q (E i x))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := jo_tangent_expansion hn.self_of_nhds he ht
    (jo_normal_tangent hN hn (Q (E i x)))
  conv_rhs => rw [← h]
  simp only [map_sum,map_smul,smul_eq_mul,higherChartShape,Matrix.of_apply,mul_comm]

private theorem nh_p_derivative {x : Plane} (hX : DifferentiableAt ℝ X x)
    (hN : DifferentiableAt ℝ N x) (hE : ∀ i, DifferentiableAt ℝ (E i) x)
    (hn : ‖N x‖ = 1) (he : Orthonormal ℝ (fun i => E i x))
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,E i y⟫ = 0)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (v : Plane) (i j : Fin 2) :
    let Γ := higherConnection E x v
    let P : Mat := Matrix.of fun k l => joP F (Z x) (E k x) (E l x)
    D (fun y => joP F (Z y) (E i y) (E j y)) x v =
      D (joP F) (Z x) (D X x v,D N x v) (E i x) (E j x) +
        (Γ * P) i j + (P * Γ.transpose) i j := by
  intro Γ P
  have hz := hX.hasFDerivAt.prodMk hN.hasFDerivAt
  have hp := (joP_diff hf).hasFDerivAt.comp (f := Z) x hz
  have h := (hp.clm_apply (hE i).hasFDerivAt).clm_apply (hE j).hasFDerivAt
  have hr (w) := joP_radial hf hh w
  rw [show D (fun y => joP F (Z y) (E i y) (E j y)) x = _ from h.fderiv]
  simp only [comp_apply,flip_apply,add_apply,ContinuousLinearMap.prod_apply,Function.comp_apply,
    higher_frame_split hn hN hE he ht,map_sub,map_sum,map_smul,sub_apply,sum_apply,smul_apply,
    smul_eq_mul,fun w => (hr w).1,fun w => (hr w).2,mul_zero,sub_zero,
    Γ,P,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
  simp only [Fin.sum_univ_two]
  ring

/-- Weak form of the contracted curvature derivative. The entries
dA are exactly those returned by `nh_trace_columns`. -/
theorem nh_trace_stationary (hr : r < R) (hp : 1 ≤ p)
    (hX : ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 X x)
    (hN : ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 N x)
    (hE : ∀ i, ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 (E i) x)
    (hn : ∀ x ∈ ball 0 R, ‖N x‖ = 1)
    (he : ∀ x ∈ ball 0 R, Orthonormal ℝ (fun i => E i x))
    (ht : ∀ x ∈ ball 0 R, ∀ i, ⟪N x,E i x⟫ = 0)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ U, ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hw : ∀ i j k, nhWeakDisk r p (b k) (fun x => higherChartShape Q N E x i j)
      (fun x => dA x k i j))
    (hs : ∀ x ∈ U, joCurvature F (X x,N x) (fun i => E i x)
      (fun i => D N x (Q (E i x))) = 0) :
    ∀ᵐ x ∂μ, ∀ v : Plane,
      let z := (X x,N x)
      let d := (D X x v,D N x v)
      let A := higherChartShape Q N E x
      (∑ i, joP F z (E i x) (∑ j, higherCovariant A (dA x) E x v i j • E j x)) =
        -D (joH F) z d - ∑ i, D (joP F) z d (E i x) (D N x (Q (E i x))) := by
  let a := fun ij : Fin 2 × Fin 2 => fun x => joP F (Z x) (E ij.1 x) (E ij.2 x)
  let u := fun ij : Fin 2 × Fin 2 => fun x => higherChartShape Q N E x ij.1 ij.2
  let du := fun ij : Fin 2 × Fin 2 => fun k x => dA x k ij.1 ij.2
  have hsub : K ⊆ ball 0 R := closedBall_subset_ball hr
  have hZ (x) (hx : x ∈ K) : ContDiffAt ℝ 1 Z x :=
    (hX x (hsub hx)).prodMk (hN x (hsub hx))
  have ha (ij) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (a ij) x := by
    have hc : ContDiffAt ℝ 1 (joP F) (Z x) :=
      (RemovalCriteria.white_coefficients_smooth (hf x hx)).fst
    exact ((hc.comp (f := Z) x (hZ x hx)).clm_apply (hE ij.1 x (hsub hx))).clm_apply
      (hE ij.2 x (hsub hx))
  have hb (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (joH F ∘ Z) x := by
    have hc : ContDiffAt ℝ 1 (joH F) (Z x) :=
      (RemovalCriteria.white_coefficients_smooth (hf x hx)).snd
    exact hc.comp x (hZ x hx)
  have hc (x) (hx : x ∈ U) (P : P₂) :=
    nh_column_contract (eventually_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hr.le hx)) hn)
      ((hN x (ball_subset_ball hr.le hx)).differentiableAt one_ne_zero)
      (he x (ball_subset_ball hr.le hx)) (ht x (ball_subset_ball hr.le hx)) Q P
  have h₀ (x) (hx : x ∈ U) : (joH F ∘ Z) x + ∑ ij, a ij x * u ij x = 0 := by
    rw [Fintype.sum_prod_type]
    unfold a u
    rw [hc x hx]
    exact hs x hx
  have hd := nh_trace_product (u := u) (du := du) hp (fun ij k => hw ij.1 ij.2 k) ha hb h₀
  filter_upwards [ae_restrict_mem measurableSet_ball,hd] with x hx h
  intro v z d A
  have hx' := ball_subset_ball hr.le hx
  have hxK := ball_subset_closedBall hx
  have hE' (i) := (hE i x hx').differentiableAt one_ne_zero
  have hX' := (hX x hx').differentiableAt one_ne_zero
  have hN' := (hN x hx').differentiableAt one_ne_zero
  have hF := hf x hxK
  have hH := (joH_diff hF).hasFDerivAt.comp (f := Z) x
    (hX'.hasFDerivAt.prodMk hN'.hasFDerivAt)
  have hP := nh_p_derivative hX' hN' hE' (hn x hx') (he x hx')
    (eventually_of_mem (isOpen_ball.mem_nhds hx') ht) hF (hh x hx) v
  let Γ := higherConnection E x v
  let P : Mat := Matrix.of fun i j => joP F z (E i x) (E j x)
  let P' : Mat := Matrix.of fun i j => D (joP F) z d (E i x) (E j x)
  let L : Mat := ∑ k, ((b).repr v k) • dA x k
  have hΓ := higher_connection_skew hE' (eventually_of_mem (isOpen_ball.mem_nhds hx') he) v
  have hv := h v
  rw [hH.fderiv,Fintype.sum_prod_type] at hv
  simp only [a,u,du,hP] at hv
  have h₁ : D (joH F) z d + ∑ i, ∑ j, (P i j * L i j +
      (P' i j + (Γ * P) i j + (P * Γ.transpose) i j) * A i j) = 0 := by
    simpa only [P,P',L,Γ,z,d,A,comp_apply,ContinuousLinearMap.prod_apply,Matrix.sum_apply,
      Matrix.smul_apply,Matrix.of_apply,smul_eq_mul] using! hv
  rw [nh_slots A P L P' Γ hΓ] at h₁
  have h₂ : (∑ i, ∑ j, P' i j * A i j) =
      ∑ i, D (joP F) z d (E i x) (D N x (Q (E i x))) := hc x hx _
  rw [h₂] at h₁
  have h₃ : (∑ i, ∑ j, P i j * (L - Γ * A - A * Γ.transpose) i j) =
      ∑ i, joP F z (E i x) (∑ j, higherCovariant A (dA x) E x v i j • E j x) := by
    simp only [map_sum,map_smul,smul_eq_mul,P,Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h₃] at h₁
  linarith only [h₁]

end RemovableSingularityLean.OneSidedCurvature

/-!
## Weak Hessian of a height in a moving frame

§2. Differentiate the two first derivatives along the
projected tangent frame by the weak product rule. Remove the frame
connection to get the Hessian used in the Jacobi operator.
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

variable {t : Plane → ℝ} {Z : Fin 2 → Fin 2 → Plane → ℝ}
  {dp : Plane → Fin 2 → Fin 2 → ℝ}

/-- Weak derivative of the jth component of the surface gradient
with respect to the kth chart coordinate. -/
@[expose] noncomputable def nhSlopePartial (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (t : Plane → ℝ) (Z : Fin 2 → Fin 2 → Plane → ℝ) (x : Plane) (k j : Fin 2) : ℝ :=
  ∑ l, ((b).repr (Q (E j x)) l * Z l k x +
    D (fun y => (b).repr (Q (E j y)) l) x (b k) * D t x (b l))

theorem nh_trace_slope_disk (hp : 1 ≤ p)
    (hw : ∀ i k, nhWeakDisk r p (b k) (fun x => D t x (b i)) (Z i k))
    (hE : ∀ i, ∀ x ∈ K, ContDiffAt ℝ 1 (E i) x) (Q : E3 →L[ℝ] Plane)
    (j k : Fin 2) :
    nhWeakDisk r p (b k) (fun x => D t x (Q (E j x)))
      (fun x => nhSlopePartial Q E t Z x k j) := by
  let a := fun l x => (b).repr (Q (E j x)) l
  have ha (l) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (a l) x := by
    unfold a
    simp only [OrthonormalBasis.repr_apply_apply]
    exact contDiffAt_const.inner ℝ (Q.contDiff.contDiffAt.comp x (hE j x hx))
  have h (l) := nh_weak_disk_mul hp (hw l k) (ha l)
  have he : (fun x => D t x (Q (E j x))) =
      fun x => ∑ l, a l x * D t x (b l) := by
    funext x
    unfold a
    simp_rw [← smul_eq_mul,← map_smul,← map_sum,(b).sum_repr]
  rw [he]
  simp only [nhSlopePartial,Fin.sum_univ_two]
  exact nh_weak_disk_add hp (h 0) (h 1)

/-- Hessian column in direction i in an orthonormal moving frame. -/
@[expose] noncomputable def nhHessianColumn (Q : E3 →L[ℝ] Plane)
    (E : Fin 2 → Plane → E3) (x : Plane) (p : Fin 2 → ℝ) (dp : Fin 2 → Fin 2 → ℝ)
    (i : Fin 2) : E3 :=
  let v := Q (E i x)
  ∑ j, ((∑ k, (b).repr v k * dp k j) - ∑ l, higherConnection E x v j l * p l) • E j x

theorem nh_hessian_paired {x : Plane} (he : Orthonormal ℝ (fun i => E i x))
    (Q : E3 →L[ℝ] Plane) (u : Fin 2 → ℝ) (dp : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    let v := Q (E i x)
    ⟪nhHessianColumn Q E x u dp i,E j x⟫ =
      (∑ k, (b).repr v k * dp k j) - ∑ l, higherConnection E x v j l * u l := by
  simp only [nhHessianColumn,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end RemovableSingularityLean.OneSidedCurvature
