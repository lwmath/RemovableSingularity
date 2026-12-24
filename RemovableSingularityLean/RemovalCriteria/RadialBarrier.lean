/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial barrier on a stationary surface

§3. The Euclidean derivatives are taken off the puncture. In a
tangent orthonormal frame the normal component of the second derivative of
the surface contributes the signed second fundamental form. The trace
estimate uses ellipticity in the radial and rotated tangent directions.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {x n : E} {e : Fin 2 → E} {τ m M R h C H₀ : ℝ} {P A : Mat₂}

/-- The ambient radial function used on the dilated cylinder. -/
@[expose] noncomputable def radialPower (τ : ℝ) (x : E) : ℝ := ‖x‖ ^ τ

theorem contDiffAt_radialPower (hx : x ≠ 0) (τ : ℝ) :
    ContDiffAt ℝ 2 (radialPower τ) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- Differentiating the τ/2 power of the squared norm needs only x ≠ 0. -/
theorem hasFDerivAt_radialPower (hx : x ≠ 0) (τ : ℝ) :
    HasFDerivAt (radialPower τ) ((τ * ‖x‖ ^ (τ - 2)) • innerSL ℝ x) x := by
  unfold radialPower
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := τ / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem fderiv_radialPower_apply (hx : x ≠ 0) (τ : ℝ) (v : E) :
    fderiv ℝ (radialPower τ) x v = τ * ‖x‖ ^ (τ - 2) * ⟪x, v⟫ := by
  rw [(hasFDerivAt_radialPower hx τ).fderiv, smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- The full bilinear Euclidean Hessian of the radial power. -/
theorem hessian_radialPower (hx : x ≠ 0) (τ : ℝ) (v w : E) :
    fderiv ℝ (fderiv ℝ (radialPower τ)) x v w =
      τ * ‖x‖ ^ (τ - 2) * (⟪v, w⟫ - (2 - τ) * (⟪x, v⟫ / ‖x‖) * (⟪x, w⟫ / ‖x‖)) := by
  have heq : fderiv ℝ (radialPower τ) =ᶠ[𝓝 x]
      fun y => (τ * radialPower (τ - 2) y) • innerSL ℝ y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (hasFDerivAt_radialPower hy τ).fderiv
  have hd := ((hasFDerivAt_radialPower hx (τ - 2)).const_mul τ).fun_smul
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  rw [heq.fderiv_eq, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, radialPower]
  change τ * ‖x‖ ^ (τ - 2) * ⟪v, w⟫ +
    τ * ((τ - 2) * ‖x‖ ^ (τ - 2 - 2) * ⟪x, v⟫) * ⟪x, w⟫ = _
  rw [Real.rpow_sub (norm_pos_iff.mpr hx) (τ - 2) 2, Real.rpow_two]
  ring

/-- The derivative along any unit vector is bounded by the radial derivative. -/
theorem abs_fderiv_radialPower_le (hx : x ≠ 0) (hτ : 0 ≤ τ) (hn : ‖n‖ = 1) :
    |fderiv ℝ (radialPower τ) x n| ≤ τ * ‖x‖ ^ (τ - 1) := by
  rw [fderiv_radialPower_apply hx, abs_mul,
    abs_of_nonneg (mul_nonneg hτ (Real.rpow_nonneg (norm_nonneg _) _))]
  have hi := abs_real_inner_le_norm x n
  rw [hn, mul_one] at hi
  rw [show τ - 1 = τ - 2 + 1 by ring, Real.rpow_add_one (norm_ne_zero_iff.mpr hx), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (mul_nonneg hτ (Real.rpow_nonneg (norm_nonneg _) _))

/-- The tangential gradient estimate used at a contact in §3. -/
theorem tangential_radialPower_le (hx : x ≠ 0) (he : Orthonormal ℝ e) (hτ : 0 ≤ τ) :
    Real.sqrt (∑ i, (fderiv ℝ (radialPower τ) x (e i)) ^ 2) ≤ τ * ‖x‖ ^ (τ - 1) := by
  have hb := he.sum_inner_products_le (s := Finset.univ) x
  simp only [Real.norm_eq_abs, sq_abs] at hb
  rw [show τ - 1 = τ - 2 + 1 by ring, Real.rpow_add_one (norm_ne_zero_iff.mpr hx),
    ← mul_assoc, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp_rw [fderiv_radialPower_apply hx, fun i => real_inner_comm (e i) x,
    mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Ambient Hessian restricted to the two tangent vectors. -/
@[expose] noncomputable def frameHessian (f : E → ℝ) (x : E) (e : Fin 2 → E) : Mat₂ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x (e i) (e j)

/-- In the convention A = Dn, a normal-coordinate chart has second derivative
−Aᵢⱼ n. Its Hessian of the restriction of f has the following entries. -/
@[expose] noncomputable def surfaceFrameHessian (f : E → ℝ) (x : E) (e : Fin 2 → E)
    (n : E) (A : Mat₂) : Mat₂ :=
  frameHessian f x e - (fderiv ℝ f x n) • A

/-- For a normal chart the signed second derivative is forced by differentiating
the orthogonality of the normal field. This realizes A as the derivative of n. -/
theorem normal_chart_second_derivative {Φ N : F → E} (hΦ : ContDiffAt ℝ 2 Φ 0)
    (hN : DifferentiableAt ℝ N 0) (hn : ‖N 0‖ = 1) {u v : F}
    (ht : ∀ᶠ z in 𝓝 0, ⟪N z, fderiv ℝ Φ z v⟫ = 0)
    (hperp : ∃ a : ℝ, fderiv ℝ (fderiv ℝ Φ) 0 u v = a • N 0) :
    fderiv ℝ (fderiv ℝ Φ) 0 u v = (-⟪fderiv ℝ N 0 u, fderiv ℝ Φ 0 v⟫) • N 0 := by
  have hd := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf := hN.hasFDerivAt.inner ℝ (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v _))
  have heq : (fun z => ⟪N z, fderiv ℝ Φ z v⟫) =ᶠ[𝓝 0] fun _ => 0 := ht
  have dz := DFunLike.congr_fun (hf.unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
    heq)) u
  obtain ⟨a, ha⟩ := hperp
  change ⟪N 0, (fderiv ℝ Φ 0) 0 + fderiv ℝ (fderiv ℝ Φ) 0 u v⟫ +
    ⟪fderiv ℝ N 0 u, fderiv ℝ Φ 0 v⟫ = 0 at dz
  rw [map_zero, zero_add, ha, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one] at dz
  rw [ha, eq_neg_of_add_eq_zero_left dz]

/-- Apply the chain rule twice to a chart centered at x with normal second
derivative. The coordinate directions b are arbitrary. -/
theorem hessian_comp_eq_surfaceFrameHessian {f : E → ℝ} {Φ : F → E}
    (b : Fin 2 → F) (hΦ : ContDiffAt ℝ 2 Φ 0) (hx : Φ 0 = x) (hf : ContDiffAt ℝ 2 f x)
    (he : ∀ i, fderiv ℝ Φ 0 (b i) = e i)
    (hA : ∀ i j, fderiv ℝ (fderiv ℝ Φ) 0 (b i) (b j) = (-A i j) • n) (i j : Fin 2) :
    fderiv ℝ (fderiv ℝ (f ∘ Φ)) 0 (b i) (b j) = surfaceFrameHessian f x e n A i j := by
  subst x
  have hd := hΦ.differentiableAt (by norm_num)
  have heq : fderiv ℝ (f ∘ Φ) =ᶠ[𝓝 0]
      fun z => ((fderiv ℝ f ∘ Φ) z).comp (fderiv ℝ Φ z) := by
    filter_upwards [hΦ.eventually (by simp), hd.continuousAt.eventually (hf.eventually (by simp))]
      with z hz hz'
    exact fderiv_comp _ (hz'.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hΦ₂ := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc := (hf₂.hasFDerivAt.comp 0 hd.hasFDerivAt).clm_comp hΦ₂.hasFDerivAt
  rw [heq.fderiv_eq, hc.fderiv]
  change fderiv ℝ f (Φ 0) (fderiv ℝ (fderiv ℝ Φ) 0 (b i) (b j)) +
      fderiv ℝ (fderiv ℝ f) (Φ 0) (fderiv ℝ Φ 0 (b i)) (fderiv ℝ Φ 0 (b j)) =
    fderiv ℝ (fderiv ℝ f) (Φ 0) (e i) (e j) - fderiv ℝ f (Φ 0) n * A i j
  rw [he, he, hA, map_smul, smul_eq_mul]
  ring

/-- The trace equation in §2 gives the normal derivative correction
of §3 for any ambient function. -/
theorem trace_surfaceFrameHessian (hstat : (P * A).trace = -H₀)
    (f : E → ℝ) (x : E) (e : Fin 2 → E) (n : E) :
    (P * surfaceFrameHessian f x e n A).trace =
      (P * frameHessian f x e).trace + H₀ * fderiv ℝ f x n := by
  rw [surfaceFrameHessian, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    hstat, smul_eq_mul]
  ring

/-- The quadratic form of an endomorphism in a tangent frame. -/
@[expose] noncomputable def frameQuadratic (P : Mat₂) (a b : ℝ) : ℝ :=
  P 0 0 * a ^ 2 + (P 0 1 + P 1 0) * a * b + P 1 1 * b ^ 2

/-- Two-sided bounds for the tangent quadratic form. -/
@[expose] def frameElliptic (m M : ℝ) (P : Mat₂) : Prop :=
  ∀ a b : ℝ, m * (a ^ 2 + b ^ 2) ≤ frameQuadratic P a b ∧
    frameQuadratic P a b ≤ M * (a ^ 2 + b ^ 2)

/-- A bound for the vertical Hessian on the normal complement gives precisely
the required ellipticity in any orthonormal tangent frame. -/
theorem frameElliptic_of_hessian {g : E → ℝ} (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hb : ∀ v : E, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) n v v ∧
      fderiv ℝ (fderiv ℝ g) n v v ≤ M * ‖v‖ ^ 2) :
    frameElliptic m M (frameHessian g n e) := by
  intro a b
  let v := a • e 0 + b • e 1
  have ht' : ⟪n, v⟫ = 0 := by
    simp only [v, inner_add_right, real_inner_smul_right, ht, mul_zero, add_zero]
  have hv : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp he, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_false, ite_true]
    ring
  have hq : frameQuadratic (frameHessian g n e) a b = fderiv ℝ (fderiv ℝ g) n v v := by
    simp only [frameQuadratic, frameHessian, Matrix.of_apply, v, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [hq, ← hv]
  exact hb v ht'

/-- Bessel's inequality controls the squared length of the projected unit radial vector. -/
theorem radial_projection_le_one (hx : x ≠ 0) (he : Orthonormal ℝ e) :
    (⟪x, e 0⟫ / ‖x‖) ^ 2 + (⟪x, e 1⟫ / ‖x‖) ^ 2 ≤ 1 := by
  have h := he.sum_inner_products_le (s := Finset.univ) x
  rw [Fin.sum_univ_two, real_inner_comm x (e 0), real_inner_comm x (e 1)] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  exact h

/-- The two-dimensional rotation identity avoids having to diagonalize P. -/
private theorem radial_trace_bound (hm : 0 < m) (hτ : τ ≤ 1) (hP : frameElliptic m M P)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) :
    m - (1 - τ) * M ≤ P.trace - (2 - τ) * frameQuadratic P a b := by
  have hp := hP 1 0
  have hq := hP 0 1
  simp only [frameQuadratic, one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_one,
    add_zero, zero_add] at hp hq
  have hM := (hm.trans_le hp.1).trans_le hp.2
  have htr : m ≤ P.trace := by rw [Matrix.trace_fin_two]; linarith only [hm, hp.1, hq.1]
  have hperp := (hP (-b) a).1
  rw [neg_sq, add_comm (b ^ 2)] at hperp
  have hrem := mul_le_mul_of_nonneg_right htr (sub_nonneg.mpr hab)
  have heq : P.trace - frameQuadratic P a b =
      P.trace * (1 - (a ^ 2 + b ^ 2)) + frameQuadratic P (-b) a := by
    rw [Matrix.trace_fin_two]
    unfold frameQuadratic
    ring
  have hu := (hP a b).2.trans (mul_le_of_le_one_right hM.le hab)
  have hu' := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hτ)
  linarith only [hperp, hrem, heq, hu']

/-- The contracted ambient Hessian in a tangent frame, including the mixed entries of P. -/
theorem trace_frameHessian_radialPower (hx : x ≠ 0) (he : Orthonormal ℝ e) (τ : ℝ) (P : Mat₂) :
    (P * frameHessian (radialPower τ) x e).trace =
      τ * ‖x‖ ^ (τ - 2) * (P.trace - (2 - τ) *
        frameQuadratic P (⟪x, e 0⟫ / ‖x‖) (⟪x, e 1⟫ / ‖x‖)) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, frameHessian,
    Matrix.of_apply, hessian_radialPower hx, orthonormal_iff_ite.mp he,
    Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_false, ite_true, frameQuadratic]
  ring

/-- The ambient lower bound of §3. -/
theorem radial_ambient_lower (hx : x ≠ 0) (he : Orthonormal ℝ e) (hm : 0 < m)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hP : frameElliptic m M P) :
    τ * ‖x‖ ^ (τ - 2) * (m - (1 - τ) * M) ≤
      (P * frameHessian (radialPower τ) x e).trace := by
  rw [trace_frameHessian_radialPower hx he]
  exact mul_le_mul_of_nonneg_left (radial_trace_bound hm hτ₁ hP (radial_projection_le_one hx he))
    (mul_nonneg hτ (Real.rpow_nonneg (norm_nonneg _) _))

/-- The only possible loss in passing to the surface is at most
|H₀| τ r^(τ−1). Stationarity gives the sign of the correction. -/
theorem radial_surface_lower (hx : x ≠ 0) (he : Orthonormal ℝ e) (hn : ‖n‖ = 1)
    (hm : 0 < m) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hP : frameElliptic m M P)
    (hstat : (P * A).trace = -H₀) :
    τ * ‖x‖ ^ (τ - 2) * (m - (1 - τ) * M - |H₀| * ‖x‖) ≤
      (P * surfaceFrameHessian (radialPower τ) x e n A).trace := by
  have ha := radial_ambient_lower hx he hm hτ hτ₁ hP
  have hcorr := (neg_le_abs (H₀ * fderiv ℝ (radialPower τ) x n)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (abs_fderiv_radialPower_le hx hτ hn) (abs_nonneg H₀)))
  rw [show τ - 1 = τ - 2 + 1 by ring, Real.rpow_add_one (norm_ne_zero_iff.mpr hx)] at hcorr
  rw [trace_surfaceFrameHessian hstat]
  linarith only [ha, hcorr]

private theorem radial_error_small (hR : 0 < R) (hC : 0 ≤ C)
    (hr : ‖x‖ ≤ R) (hh : 0 ≤ h) (hs : h ≤ m / 4 / ((C + 1) * R)) (hH : |H₀| ≤ C * h) :
    |H₀| * ‖x‖ ≤ m / 4 := by
  calc
    _ ≤ (C + 1) * h * R := mul_le_mul
      (hH.trans (mul_le_mul_of_nonneg_right (by linarith) hh)) hr (norm_nonneg _) (by positivity)
    _ = h * ((C + 1) * R) := by ring
    _ ≤ m / 4 := (le_div_iff₀ (by positivity : 0 < (C + 1) * R)).mp hs

/-- Second inequality of §3. The exponent and positive constant
are uniform in the frame and point. Only the small-scale threshold uses the
radius bound R and the coefficient bound C. One can take R = 2 on the cylinder. -/
theorem exists_radial_barrier (hm : 0 < m) (hmM : m ≤ M) :
    ∃ τ c : ℝ, 0 < τ ∧ τ < 1 ∧ 1 - τ < m / M ∧ 0 < c ∧
      ∀ R C : ℝ, 0 < R → 0 ≤ C → ∃ h₀ : ℝ, 0 < h₀ ∧
        ∀ {h H₀ : ℝ} {x n : E} {e : Fin 2 → E} {P A : Mat₂},
          0 ≤ h → h ≤ h₀ → x ≠ 0 → ‖x‖ ≤ R → Orthonormal ℝ e → ‖n‖ = 1 →
          frameElliptic m M P → (P * A).trace = -H₀ → |H₀| ≤ C * h →
          c * ‖x‖ ^ (τ - 2) ≤ (P * surfaceFrameHessian (radialPower τ) x e n A).trace := by
  have hM := hm.trans_le hmM
  let τ := 1 - m / M / 2
  have hu := (div_le_one hM).mpr hmM
  have hv := div_pos hm hM
  have hτ : 0 < τ := by unfold τ; linarith only [hu]
  have hτ₁ : τ < 1 := by unfold τ; linarith only [hv]
  refine ⟨τ, τ * (m / 4), hτ, hτ₁, by unfold τ; linarith only [hv], by positivity, ?_⟩
  intro R C hR hC
  refine ⟨m / 4 / ((C + 1) * R), by positivity, ?_⟩
  intro h H₀ x n e P A hh hs hx hr he hn hP hstat hH
  have heq : (1 - τ) * M = m / 2 := by
    unfold τ
    rw [sub_sub_cancel, div_mul_eq_mul_div, div_mul_cancel₀ _ hM.ne']
  have herr := radial_error_small hR hC hr hh hs hH
  calc
    _ = τ * ‖x‖ ^ (τ - 2) * (m / 4) := by ring
    _ ≤ τ * ‖x‖ ^ (τ - 2) * (m - (1 - τ) * M - |H₀| * ‖x‖) :=
      mul_le_mul_of_nonneg_left (by linarith only [heq, herr]) (by positivity)
    _ ≤ _ := radial_surface_lower hx he hn hm hτ.le hτ₁.le hP hstat

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The sum of the three mixed derivatives H₀ of §2. -/
@[expose] noncomputable def mixedNormalTrace (G : E → E → ℝ) (x n : E) : ℝ :=
  ∑ i, ⟪b₃ i, fderiv ℝ (fun y => gradient (G y) n) x (b₃ i)⟫

/-- Each position derivative of the rescaled integrand gains a factor of h. -/
theorem mixedNormalTrace_dilate (G : E → E → ℝ) (h : ℝ) (x n : E) :
    mixedNormalTrace (fun y => G (h • y)) x n = h * mixedNormalTrace G (h • x) n := by
  unfold mixedNormalTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_comp_smul (f := fun y => gradient (G y) n), smul_apply, real_inner_smul_right]

theorem abs_mixedNormalTrace_le {G : E → E → ℝ} {B : ℝ}
    (hB : ‖fderiv ℝ (fun y => gradient (G y) n) x‖ ≤ B) :
    |mixedNormalTrace G x n| ≤ 3 * B := by
  let T := fderiv ℝ (fun y => gradient (G y) n) x
  have hb (i : Fin 3) : ‖b₃ i‖ = 1 := (b₃).orthonormal.1 i
  calc
    _ ≤ ∑ i, |⟪b₃ i, T (b₃ i)⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, B := by
      refine Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans ?_
      rw [hb, one_mul]
      exact (T.le_opNorm _).trans (by rw [hb, mul_one]; exact hB)
    _ = _ := by simp

/-- The vertical operator norm gives the upper quadratic bound in H2. -/
private theorem vertical_hessian_le {g : E → ℝ} (hb : ‖fderiv ℝ (fderiv ℝ g) n‖ ≤ M)
    (v : E) : fderiv ℝ (fderiv ℝ g) n v v ≤ M * ‖v‖ ^ 2 := by
  let L := fderiv ℝ (fderiv ℝ g) n
  have h := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
  rw [sq, ← mul_assoc]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    (((L v).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))))

/-- With the actual derivatives of the scaled integrand, the mixed-derivative
estimate and H2–H3 imply the surface barrier throughout the working region.
The only equation on A is the stationary trace identity. -/
theorem exists_scaled_radial_barrier (hm : 0 < m) (hmM : m ≤ M) :
    ∃ τ c : ℝ, 0 < τ ∧ τ < 1 ∧ 1 - τ < m / M ∧ 0 < c ∧
      ∀ R B : ℝ, 0 < R → 0 ≤ B → ∃ h₀ : ℝ, 0 < h₀ ∧
        ∀ {G : E → E → ℝ} {h : ℝ} {x n : E} {e : Fin 2 → E} {A : Mat₂},
          0 ≤ h → h ≤ h₀ → x ≠ 0 → ‖x‖ ≤ R → Orthonormal ℝ e → ‖n‖ = 1 →
          (∀ i, ⟪n, e i⟫ = 0) →
          ‖fderiv ℝ (fun y => gradient (G y) n) (h • x)‖ ≤ B →
          ‖fderiv ℝ (fderiv ℝ (G (h • x))) n‖ ≤ M →
          (∀ v : E, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G (h • x))) n v v) →
          let P := frameHessian (G (h • x)) n e
          (P * A).trace = -mixedNormalTrace (fun y => G (h • y)) x n →
          c * ‖x‖ ^ (τ - 2) ≤ (P * surfaceFrameHessian (radialPower τ) x e n A).trace := by
  obtain ⟨τ, c, hτ, hτ₁, hgap, hc, hbar⟩ := exists_radial_barrier hm hmM
  refine ⟨τ, c, hτ, hτ₁, hgap, hc, fun R B hR hB => ?_⟩
  obtain ⟨h₀, hpos, hbound⟩ := hbar R (3 * B) hR (by positivity)
  refine ⟨h₀, hpos, ?_⟩
  intro G h x n e A hh hs hx hr he hn ht hmix hu hl P hstat
  have hP : frameElliptic m M P :=
    frameElliptic_of_hessian he ht fun v hv => ⟨hl v hv, vertical_hessian_le hu v⟩
  apply hbound hh hs hx hr he hn hP hstat
  rw [mixedNormalTrace_dilate, abs_mul, abs_of_nonneg hh, mul_comm h]
  exact mul_le_mul_of_nonneg_right (abs_mixedNormalTrace_le hmix) hh

end RemovableSingularityLean.RemovalCriteria
