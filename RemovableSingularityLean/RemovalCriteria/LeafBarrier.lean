/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The defining function of a stationary comparison leaf

§3. Translate vertically from a surface point to the leaf and use
the closer of its two unit normals. In fixed ambient coordinates the
contraction can be compared without differentiating a moving tangent frame.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ

variable {x n u v p : E} {D : E → ℝ} {e : Fin 2 → E}
  {G : E → E → ℝ} {B L d c τ ε : ℝ} {A : Mat₂}

/-- Height above a graph over the orthogonal complement of a unit axis u.
The extension of the graphing function away from that plane is immaterial. -/
@[expose] noncomputable def graphHeight (u : E) (w : E → ℝ) (x : E) : ℝ :=
  ⟪u, x⟫ - w (x - ⟪u, x⟫ • u)

theorem graphHeight_translate (hu : ‖u‖ = 1) (w : E → ℝ) (x : E) (t : ℝ) :
    graphHeight u w (x + t • u) = graphHeight u w x + t := by
  unfold graphHeight
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    add_smul, show x + t • u - (⟪u, x⟫ • u + t • u) = x - ⟪u, x⟫ • u by abel]
  ring

/-- For a C² extension of the graphing function, orthogonal projection to
the base plane does not increase either derivative bound. -/
theorem graphHeight_jet_bounds {w : E → ℝ} (hu : ‖u‖ = 1)
    (hc : ContDiffAt ℝ 2 w (x - ⟪u, x⟫ • u))
    (h₁ : ‖fderiv ℝ w (x - ⟪u, x⟫ • u)‖ ≤ 1)
    (h₂ : ‖fderiv ℝ (fderiv ℝ w) (x - ⟪u, x⟫ • u)‖ ≤ d) :
    ContDiffAt ℝ 2 (graphHeight u w) x ∧ ‖fderiv ℝ (graphHeight u w) x‖ ≤ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (graphHeight u w)) x‖ ≤ d := by
  let S := innerSL ℝ u
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - S.smulRight u
  let T := (ContinuousLinearMap.compL ℝ E E ℝ).flip Q
  have hQ : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun z => ?_
    change ‖z - ⟪u, z⟫ • u‖ ≤ 1 * ‖z‖
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm u z]
    linarith only [sq_nonneg ⟪u, z⟫]
  have hT : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun L => ?_
    rw [one_mul]
    exact (L.opNorm_comp_le Q).trans (mul_le_of_le_one_right (norm_nonneg L) hQ)
  change ContDiffAt ℝ 2 w (Q x) at hc
  change ‖fderiv ℝ w (Q x)‖ ≤ 1 at h₁
  change ‖fderiv ℝ (fderiv ℝ w) (Q x)‖ ≤ d at h₂
  have hd : fderiv ℝ (graphHeight u w) =ᶠ[𝓝 x] fun y => S - T (fderiv ℝ w (Q y)) := by
    filter_upwards [Q.continuous.continuousAt.eventually (hc.eventually (by simp))] with y hy
    exact (S.hasFDerivAt.sub ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      Q.hasFDerivAt)).fderiv
  refine ⟨S.contDiff.contDiffAt.sub (hc.comp x Q.contDiff.contDiffAt), ?_, ?_⟩
  · rw [hd.eq_of_nhds]
    refine (norm_sub_le _ _).trans ?_
    have hs : ‖S‖ = 1 := (innerSL_apply_norm ℝ u).trans hu
    have ht := (T.le_opNorm _).trans (mul_le_mul hT h₁ (norm_nonneg (fderiv ℝ w (Q x))) zero_le_one)
    linarith only [hs, ht]
  · have hw := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hf := (T.hasFDerivAt.comp x (hw.hasFDerivAt.comp x Q.hasFDerivAt)).const_sub S
    rw [hd.fderiv_eq]
    change ‖fderiv ℝ (fun y => S - (T ∘ (fderiv ℝ w ∘ Q)) y) x‖ ≤ d
    rw [hf.fderiv, ContinuousLinearMap.opNorm_neg]
    refine (T.opNorm_comp_le _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg ((fderiv ℝ (fderiv ℝ w) (Q x)).comp Q)) hT).trans ?_
    exact ((fderiv ℝ (fderiv ℝ w) (Q x)).opNorm_comp_le Q).trans
      ((mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fderiv ℝ w) (Q x))) hQ).trans h₂)

/-- The opposite signed defining function uses the opposite vertical direction. -/
theorem neg_leaf_translate (ht : ∀ y : E, ∀ t : ℝ, D (y + t • u) = D y + t)
    (x : E) (t : ℝ) : (-D) (x + t • (-u)) = (-D) x + t := by
  rw [Pi.neg_apply, Pi.neg_apply, smul_neg, ← neg_smul, ht]
  ring

/-- Axial translation to the zero level. -/
@[expose] noncomputable def leafPoint (D : E → ℝ) (u x : E) : E :=
  x + (-D x) • u

/-- The first and second derivatives are constant on the vertical line. -/
theorem leafPoint_jet (hu : ‖u‖ = 1)
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • u) = D y + t) (x : E) :
    D (leafPoint D u x) = 0 ∧ ‖x - leafPoint D u x‖ = |D x| ∧
    fderiv ℝ D (leafPoint D u x) = fderiv ℝ D x ∧
    fderiv ℝ (fderiv ℝ D) (leafPoint D u x) = fderiv ℝ (fderiv ℝ D) x := by
  have hd (t : ℝ) (y : E) : fderiv ℝ D (y + t • u) = fderiv ℝ D y := by
    rw [← fderiv_comp_add_right, show (fun z => D (z + t • u)) = fun z => D z + t from
      funext (fun z => ht z t), fderiv_add_const]
  unfold leafPoint
  refine ⟨by rw [ht, add_neg_cancel], ?_, hd _ _, ?_⟩
  · rw [← norm_neg, neg_sub, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg]
  · rw [← fderiv_comp_add_right, show (fun y => fderiv ℝ D (y + (-D x) • u)) = fderiv ℝ D from
      funext (hd _)]

/-- True derivative along the graph axis. -/
theorem leaf_axial_derivative (ht : ∀ y : E, ∀ t : ℝ, D (y + t • u) = D y + t)
    (hd : DifferentiableAt ℝ D x) : fderiv ℝ D x u = 1 := by
  have h : HasDerivAt (fun t : ℝ => D (x + t • u)) (fderiv ℝ D x u) 0 :=
    hd.hasFDerivAt.hasLineDerivAt u
  simp only [ht] at h
  exact h.unique ((hasDerivAt_id' (0 : ℝ)).const_add (D x))

/-- The unit normal pointing along the ambient gradient. -/
@[expose] noncomputable def leafNormal (D : E → ℝ) (x : E) : E :=
  ‖gradient D x‖⁻¹ • gradient D x

/-- Norm of the tangential gradient on the surface with normal n. -/
@[expose] noncomputable def tangentGradientNorm (D : E → ℝ) (x n : E) : ℝ :=
  ‖gradient D x - ⟪gradient D x, n⟫ • n‖

private theorem gradient_one_le (hu : ‖u‖ = 1)
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • u) = D y + t)
    (hd : DifferentiableAt ℝ D x) : 1 ≤ ‖gradient D x‖ := by
  have h := abs_real_inner_le_norm (gradient D x) u
  rw [inner_gradient_left, leaf_axial_derivative ht hd, abs_one, hu, mul_one] at h
  exact h

private theorem unit_tilt_one_side (hn : ‖n‖ = 1) (hv : 1 ≤ ‖v‖) (h : 0 ≤ ⟪v, n⟫) :
    ‖n - ‖v‖⁻¹ • v‖ ≤ 2 * ‖v - ⟪v, n⟫ • n‖ := by
  have hp := zero_lt_one.trans_le hv
  have ha : ‖⟪v, n⟫ • n‖ = ⟪v, n⟫ := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg h]
  calc
    _ ≤ ‖v‖ * ‖n - ‖v‖⁻¹ • v‖ := le_mul_of_one_le_left (norm_nonneg _) hv
    _ = ‖‖v‖ • n - v‖ := by
      rw [← norm_smul_of_nonneg hp.le, smul_sub, smul_inv_smul₀ hp.ne']
    _ ≤ ‖‖v‖ • n - ⟪v, n⟫ • n‖ + ‖⟪v, n⟫ • n - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [← sub_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, norm_sub_rev _ v, two_mul]
      exact add_le_add_left (by simpa only [ha] using abs_norm_sub_norm_le v (⟪v, n⟫ • n)) _

/-- The closer of the two graph normals is controlled by the tangential gradient. -/
theorem exists_close_leafNormal (hu : ‖u‖ = 1)
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • u) = D y + t)
    (hd : DifferentiableAt ℝ D x) (hn : ‖n‖ = 1) :
    ∃ ν : E, (ν = leafNormal D x ∨ ν = -leafNormal D x) ∧ ‖ν‖ = 1 ∧
      ‖n - ν‖ ≤ 2 * tangentGradientNorm D x n := by
  have hv := gradient_one_le hu ht hd
  have hw : ‖leafNormal D x‖ = 1 := by
    rw [leafNormal, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (zero_lt_one.trans_le hv).ne']
  rcases le_total 0 ⟪gradient D x, n⟫ with h | h
  · exact ⟨_, Or.inl rfl, hw, unit_tilt_one_side hn hv h⟩
  · refine ⟨_, Or.inr rfl, by rw [norm_neg, hw], ?_⟩
    have hh := unit_tilt_one_side (v := -gradient D x) hn
      (by rw [norm_neg]; exact hv) (by rw [inner_neg_left]; exact neg_nonneg.mpr h)
    rw [norm_neg, smul_neg, inner_neg_left, neg_smul, neg_sub_neg,
      norm_sub_rev _ (gradient D x)] at hh
    exact hh

private theorem tangent_basis (he : Orthonormal ℝ e) (hn : ‖n‖ = 1)
    (ht : ∀ i, ⟪n, e i⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = e 0 ∧ b 1 = e 1 ∧ b 2 = n := by
  let w : Fin 3 → E := ![e 0, e 1, n]
  have hr (i : Fin 2) : ⟪e i, n⟫ = 0 := (real_inner_comm n (e i)).trans (ht i)
  have hw : Orthonormal ℝ w := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [w, orthonormal_iff_ite.mp he, ht, hr, hn, he.1]
  have hspan := hw.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  refine ⟨OrthonormalBasis.mk hw hspan.ge, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact ⟨rfl, rfl, rfl⟩

/-- Tangential gradient norm in any orthonormal frame of the tangent plane. -/
theorem tangentGradientNorm_eq_sqrt (he : Orthonormal ℝ e) (hn : ‖n‖ = 1)
    (ht : ∀ i, ⟪n, e i⟫ = 0) (D : E → ℝ) (x : E) :
    tangentGradientNorm D x n = Real.sqrt (∑ i, (fderiv ℝ D x (e i)) ^ 2) := by
  obtain ⟨b, hb₀, hb₁, hb₂⟩ := tangent_basis he hn ht
  have hv := b.sum_sq_inner_left (gradient D x - ⟪gradient D x, n⟫ • n)
  rw [Fin.sum_univ_three, hb₀, hb₁, hb₂] at hv
  simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    ht, one_pow, mul_one, sub_self, mul_zero, sub_zero, inner_gradient_left, zero_pow
      (by decide : 2 ≠ 0), add_zero] at hv
  rw [Fin.sum_univ_two, hv, Real.sqrt_sq (norm_nonneg _), tangentGradientNorm, inner_gradient_left]

/-- Contraction in the fixed ambient basis. -/
@[expose] noncomputable def ambientPair (P Q : Bilin) : ℝ :=
  ∑ i, ∑ j, P (b₃ i) (b₃ j) * Q (b₃ j) (b₃ i)

private theorem sum_forms (S T : E →L[ℝ] ℝ) (b : OrthonormalBasis (Fin 3) ℝ E) :
    ∑ i, S (b i) * T (b i) = ⟪(toDual ℝ E).symm S, (toDual ℝ E).symm T⟫ := by
  rw [← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm ((toDual ℝ E).symm T) (b i), toDual_symm_apply, toDual_symm_apply]

private theorem ambientPair_eq_sum (P Q : Bilin) (b : OrthonormalBasis (Fin 3) ℝ E) :
    ambientPair P Q = ∑ i, ∑ j, P (b i) (b j) * Q (b j) (b i) := by
  calc
    _ = ∑ i, ∑ j, P (b₃ i) (b j) * Q (b j) (b₃ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (sum_forms (P (b₃ i)) (Q.flip (b₃ i)) b₃).trans
        (sum_forms (P (b₃ i)) (Q.flip (b₃ i)) b).symm
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => P (b i) (b j) * Q (b j) (b i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (sum_forms (P.flip (b j)) (Q (b j)) b₃).trans
        (sum_forms (P.flip (b j)) (Q (b j)) b).symm

private theorem ambientPair_sub (P P' Q : Bilin) :
    ambientPair P Q - ambientPair P' Q = ambientPair (P - P') Q := by
  simp only [ambientPair, sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem abs_ambientPair_le (P Q : Bilin) :
    |ambientPair P Q| ≤ 9 * (‖P‖ * ‖Q‖) := by
  have hb (i : Fin 3) : ‖b₃ i‖ = 1 := (b₃).orthonormal.1 i
  have h (S : Bilin) (i j : Fin 3) : |S (b₃ i) (b₃ j)| ≤ ‖S‖ := by
    rw [← Real.norm_eq_abs]
    refine ((S (b₃ i)).le_opNorm _).trans ?_
    rw [hb, mul_one]
    exact (S.le_opNorm _).trans (by rw [hb, mul_one])
  calc
    _ ≤ ∑ i, |∑ j, P (b₃ i) (b₃ j) * Q (b₃ j) (b₃ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, ‖P‖ * ‖Q‖ := by
      refine Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (h P i j) (h Q j i) (abs_nonneg _) (norm_nonneg P)
    _ = _ := by simp; ring

/-- Only variation of coefficients enters the comparison at two points
on one vertical line. -/
private theorem coefficient_error {P Q S : Bilin} {J K a : ℝ} {ν : E} {T : E →L[ℝ] ℝ}
    (hn : ‖n‖ = 1) (ha : ‖n - ν‖ ≤ a) (hB : 0 ≤ B) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hS : ‖S‖ ≤ d) (hT : ‖T‖ ≤ L)
    (hP : ‖P - Q‖ ≤ B * a) (hJ : |J - K| ≤ d * a) (hK : |K| ≤ d) :
    |ambientPair P S + J * T n - (ambientPair Q S + K * T ν)| ≤
      (9 * B + 2 * L) * d * a := by
  have hapos := (norm_nonneg _).trans ha
  have hc : |ambientPair P S - ambientPair Q S| ≤ 9 * (B * a * d) := by
    rw [ambientPair_sub]
    exact (abs_ambientPair_le _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hP hS (norm_nonneg S) (by positivity)) (by norm_num))
  have ht : |T n| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (T.le_opNorm _).trans (by rw [hn, mul_one]; exact hT)
  have ht' : |T (n - ν)| ≤ L * a := by
    rw [← Real.norm_eq_abs]
    exact (T.le_opNorm _).trans (mul_le_mul hT ha (norm_nonneg _) hL)
  have hj : |(J - K) * T n| ≤ d * a * L := by
    rw [abs_mul]
    exact mul_le_mul hJ ht (abs_nonneg _) (by positivity)
  have hk : |K * T (n - ν)| ≤ d * (L * a) := by
    rw [abs_mul]
    exact mul_le_mul hK ht' (abs_nonneg _) hd
  calc
    _ = |(ambientPair P S - ambientPair Q S) + (J - K) * T n + K * T (n - ν)| := by
      rw [map_sub]
      congr 1
      ring
    _ ≤ 9 * (B * a * d) + d * a * L + d * (L * a) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hc hj)) hk)
    _ = _ := by ring

private theorem homogeneous_hessian_normal {g : E → ℝ}
    (hh : ∀ (z : E) (t : ℝ), g (t • z) = |t| * g z)
    (hc : ContDiffAt ℝ 2 g n) : fderiv ℝ (fderiv ℝ g) n n = 0 := by
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq
    (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  rw [zero_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have heq : (fun y => g (t • y)) = t • g := by
    funext y
    rw [hh, abs_of_pos ht]
    rfl
  rw [one_smul]
  apply (smul_right_inj (ne_of_gt ht)).mp
  rw [← fderiv_comp_smul, heq, fderiv_const_smul_field, Pi.smul_apply]

/-- Homogeneity removes the normal entries in the fixed ambient contraction.
The remaining 2 × 2 contraction is in the actual tangent frame. -/
theorem ambientPair_eq_trace {g : E → ℝ} (he : Orthonormal ℝ e) (hn : ‖n‖ = 1)
    (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hh : ∀ (z : E) (t : ℝ), g (t • z) = |t| * g z) (hc : ContDiffAt ℝ 2 g n)
    (D : E → ℝ) (x : E) :
    ambientPair (fderiv ℝ (fderiv ℝ g) n) (fderiv ℝ (fderiv ℝ D) x) =
      (frameHessian g n e * frameHessian D x e).trace := by
  obtain ⟨b, hb₀, hb₁, hb₂⟩ := tangent_basis he hn ht
  have hz := homogeneous_hessian_normal hh hc
  have hz' (v : E) : fderiv ℝ (fderiv ℝ g) n v n = 0 := by
    rw [hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) v n, hz, zero_apply]
  rw [ambientPair_eq_sum _ _ b]
  simp only [Fin.sum_univ_three, hb₀, hb₁, hb₂, hz, hz', zero_apply, zero_mul,
    add_zero, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, frameHessian,
    Matrix.of_apply]

/-- The operator of §3 in ambient coordinates, acting on a defining function. -/
@[expose] noncomputable def leafOperator (G : E → E → ℝ) (D : E → ℝ) (x n : E) : ℝ :=
  ambientPair (fderiv ℝ (fderiv ℝ (G x)) n) (fderiv ℝ (fderiv ℝ D) x) +
    mixedNormalTrace G x n * fderiv ℝ D x n

/-- On a stationary surface the operator computes the intrinsic trace. -/
theorem leafOperator_eq_trace (he : Orthonormal ℝ e) (hn : ‖n‖ = 1)
    (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hh : ∀ (z : E) (t : ℝ), G x (t • z) = |t| * G x z) (hc : ContDiffAt ℝ 2 (G x) n)
    (hstat : (frameHessian (G x) n e * A).trace = -mixedNormalTrace G x n)
    (D : E → ℝ) :
    leafOperator G D x n = (frameHessian (G x) n e * surfaceFrameHessian D x e n A).trace := by
  rw [leafOperator, ambientPair_eq_trace he hn ht hh hc, trace_surfaceFrameHessian hstat]

/-- If a stationary chart lies in a level set, the leaf operator vanishes
there. The hypothesis on the chart's second derivative is the normal
coordinate identity from normal_chart_second_derivative. -/
theorem leafOperator_zero_of_stationary_leaf {Φ : F → E}
    (b : Fin 2 → F) (hΦ : ContDiffAt ℝ 2 Φ 0) (hx : Φ 0 = x) (hD : ContDiffAt ℝ 2 D x)
    (hlevel : D ∘ Φ =ᶠ[𝓝 0] fun _ => 0)
    (he : Orthonormal ℝ e) (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hframe : ∀ i, fderiv ℝ Φ 0 (b i) = e i)
    (hA : ∀ i j, fderiv ℝ (fderiv ℝ Φ) 0 (b i) (b j) = (-A i j) • n)
    (hh : ∀ (z : E) (t : ℝ), G x (t • z) = |t| * G x z) (hc : ContDiffAt ℝ 2 (G x) n)
    (hstat : (frameHessian (G x) n e * A).trace = -mixedNormalTrace G x n) :
    leafOperator G D x n = 0 := by
  have hz : fderiv ℝ (fderiv ℝ (D ∘ Φ)) 0 = 0 := by
    rw [hlevel.fderiv.fderiv_eq, fderiv_fun_const, fderiv_zero, Pi.zero_apply]
  have hS : surfaceFrameHessian D x e n A = 0 := by
    ext i j
    rw [← hessian_comp_eq_surfaceFrameHessian b hΦ hx hD hframe hA, hz, zero_apply, zero_apply]
    rfl
  rw [leafOperator_eq_trace he hn ht hh hc hstat, hS, mul_zero, Matrix.trace_zero]

private theorem even_normal_fderiv (hh : ∀ z, D (-z) = D z) (v : E) :
    fderiv ℝ D (-v) = -fderiv ℝ D v := by
  have h := fderiv_comp_smul (f := D) (x := v) (-1 : ℝ)
  simp only [neg_one_smul, hh] at h
  rw [h, neg_neg]

/-- Reversing the graph normal preserves the operator for an even integrand. -/
theorem leafOperator_neg_normal (hh : ∀ y z, G y (-z) = G y z)
    (D : E → ℝ) (x n : E) : leafOperator G D x (-n) = leafOperator G D x n := by
  have hP : fderiv ℝ (fderiv ℝ (G x)) (-n) = fderiv ℝ (fderiv ℝ (G x)) n := by
    have h := fderiv_comp_smul (f := fderiv ℝ (G x)) (x := n) (-1 : ℝ)
    simp only [neg_one_smul, even_normal_fderiv (hh x), fderiv_fun_neg] at h
    exact neg_injective h.symm
  have hgrad : (fun y => gradient (G y) (-n)) = fun y => -gradient (G y) n := by
    funext y
    rw [gradient, gradient, even_normal_fderiv (hh y), map_neg]
  have hH : mixedNormalTrace G x (-n) = -mixedNormalTrace G x n := by
    unfold mixedNormalTrace
    simp only [hgrad, fderiv_fun_neg, neg_apply, inner_neg_right, Finset.sum_neg_distrib]
  rw [leafOperator, leafOperator, hP, hH, map_neg, neg_mul_neg]

/-- The coefficient estimates used at the two ends of a vertical segment.
B controls the Hessian of the integrand. The small parameter d controls
the zeroth-order coefficient and its Lipschitz bound. -/
@[expose] def leafCoefficientBounds (G : E → E → ℝ) (x p n : E) (B d : ℝ) : Prop :=
  ∀ ν : E, ‖ν‖ = 1 →
    ‖fderiv ℝ (fderiv ℝ (G x)) n - fderiv ℝ (fderiv ℝ (G p)) ν‖ ≤
      B * (‖x - p‖ + ‖n - ν‖) ∧
    |mixedNormalTrace G x n - mixedNormalTrace G p ν| ≤ d * (‖x - p‖ + ‖n - ν‖) ∧
    |mixedNormalTrace G p ν| ≤ d

/-- Fixed Lipschitz bounds for the original coefficients yield the small
mixed trace and its small Lipschitz bound in dilated coordinates. -/
theorem leafCoefficientBounds_dilate {h : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hB : 0 ≤ B)
    (hs : h * B ≤ d) (hb : leafCoefficientBounds G (h • x) (h • p) n B B) :
    leafCoefficientBounds (fun y => G (h • y)) x p n B d := by
  intro ν hν
  obtain ⟨hbP, hbH, hb₀⟩ := hb ν hν
  have hr : B * (‖h • x - h • p‖ + ‖n - ν‖) ≤ B * (‖x - p‖ + ‖n - ν‖) := by
    rw [← smul_sub, norm_smul_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hh₁) _) hB
  refine ⟨hbP.trans hr, ?_, ?_⟩
  · rw [mixedNormalTrace_dilate, mixedNormalTrace_dilate, ← mul_sub, abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left (hbH.trans hr) hh).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · rw [mixedNormalTrace_dilate, abs_mul, abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left hb₀ hh).trans hs

/-- First inequality of §3. The Hessian bound d and the small
coefficient bounds give a common prefactor 2(9B+2L)d. -/
theorem leaf_barrier_estimate (hu : ‖u‖ = 1)
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • u) = D y + t)
    (hd : DifferentiableAt ℝ D x) (hB : 0 ≤ B) (hL : 0 ≤ L) (hd₀ : 0 ≤ d)
    (hD : ‖fderiv ℝ D x‖ ≤ L) (hD₂ : ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ d)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (htan : ∀ i, ⟪n, e i⟫ = 0)
    (hh : ∀ (z : E) (t : ℝ), G x (t • z) = |t| * G x z) (hc : ContDiffAt ℝ 2 (G x) n)
    (hstat : (frameHessian (G x) n e * A).trace = -mixedNormalTrace G x n)
    (hcoeff : leafCoefficientBounds G x (leafPoint D u x) n B d)
    (hvan : ∀ ν : E, ν = leafNormal D (leafPoint D u x) ∨ ν = -leafNormal D (leafPoint D u x) →
      leafOperator G D (leafPoint D u x) ν = 0) :
    |(frameHessian (G x) n e * surfaceFrameHessian D x e n A).trace| ≤
      2 * (9 * B + 2 * L) * d * (tangentGradientNorm D x n + |D x|) := by
  obtain ⟨_, hp, hfd, hfd₂⟩ := leafPoint_jet hu ht x
  have hnorm : leafNormal D (leafPoint D u x) = leafNormal D x := by
    unfold leafNormal gradient
    rw [hfd]
  obtain ⟨ν, hs, hν, htilt⟩ := exists_close_leafNormal hu ht hd hn
  have hz := hvan ν (by rw [hnorm]; exact hs)
  obtain ⟨hP, hJ, hK⟩ := hcoeff ν hν
  have h := coefficient_error (ν := ν) hn
    (le_add_of_nonneg_left (norm_nonneg (x - leafPoint D u x)))
    hB hL hd₀ hD₂ hD hP hJ hK
  rw [← leafOperator_eq_trace he hn htan hh hc hstat,
    ← sub_zero (leafOperator G D x n), ← hz, leafOperator, leafOperator, hfd₂, hfd]
  refine h.trans ?_
  rw [hp]
  calc
    _ ≤ (9 * B + 2 * L) * d * (2 * (tangentGradientNorm D x n + |D x|)) :=
      mul_le_mul_of_nonneg_left (by linarith only [htilt, abs_nonneg (D x)]) (by positivity)
    _ = _ := by ring

/-- The numerical smallness needed by the sliding comparison can be chosen
uniformly before the point and the leaf. -/
theorem exists_leaf_barrier_smallness (hB : 0 ≤ B) (hL : 0 ≤ L) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ 0 ≤ 2 * (9 * B + 2 * L) * d ∧ 2 * (2 * (9 * B + 2 * L) * d) < c := by
  let d := c / (4 * (9 * B + 2 * L + 1))
  have hd : 0 < d := by unfold d; positivity
  have he : d * (4 * (9 * B + 2 * L + 1)) = c := div_mul_cancel₀ _ (by positivity)
  exact ⟨d, hd, by positivity, by linarith only [he, hd]⟩

/-- First derivative test in a chart at an interior maximum of D + ε r^τ.
Its conclusion is the gradient input to the sliding argument. -/
theorem tangentGradientNorm_le_of_contact {Φ : F → E}
    (b : Fin 2 → F) (hΦ : DifferentiableAt ℝ Φ 0) (hpoint : Φ 0 = x)
    (hx : x ≠ 0) (hd : DifferentiableAt ℝ D x)
    (he : Orthonormal ℝ e) (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hframe : ∀ i, fderiv ℝ Φ 0 (b i) = e i) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hmax : IsLocalMax (fun y => D (Φ y) + ε * ‖Φ y‖ ^ τ) 0) :
    tangentGradientNorm D x n ≤ ε * τ * ‖x‖ ^ (τ - 1) := by
  subst x
  have hr := (hasFDerivAt_radialPower hx τ).differentiableAt.hasFDerivAt
  have hf := (hd.hasFDerivAt.comp 0 hΦ.hasFDerivAt).fun_add
    ((hr.comp 0 hΦ.hasFDerivAt).const_mul ε)
  have hz := hmax.hasFDerivAt_eq_zero hf
  have heq (i : Fin 2) : fderiv ℝ D (Φ 0) (e i) =
      -(ε * fderiv ℝ (radialPower τ) (Φ 0) (e i)) := by
    have h := DFunLike.congr_fun hz (b i)
    simp only [add_apply, ContinuousLinearMap.comp_apply, hframe, smul_apply, smul_eq_mul,
      zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [tangentGradientNorm_eq_sqrt he hn ht]
  simp_rw [heq, neg_sq, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangential_radialPower_le hx he hτ) hε

/-- The linear lower bound at the puncture used to start the slide. -/
theorem leaf_linear_lower {S : Set E} (hs : Convex ℝ S) (h₀ : (0 : E) ∈ S) (hx : x ∈ S)
    (hz : D 0 = 0) (hd : ∀ y ∈ S, DifferentiableAt ℝ D y)
    (hb : ∀ y ∈ S, ‖fderiv ℝ D y‖ ≤ L) : -(L * ‖x‖) ≤ D x := by
  have h := hs.norm_image_sub_le_of_norm_fderiv_le hd hb h₀ hx
  rw [hz, sub_zero, sub_zero, Real.norm_eq_abs] at h
  exact (abs_le.mp h).1

end RemovableSingularityLean.RemovalCriteria
