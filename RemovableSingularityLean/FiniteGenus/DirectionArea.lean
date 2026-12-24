/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RimSphere
public import RemovableSingularityLean.RemovalCriteria.StrongEquation
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Jacobian of the direction of tangency

§2 and §3. The matrix bound assumes the differentiated
normal-matching equation for a direction chart. The shape operator minus
the position derivative of the disk normal factors through the actual
differential of the tangency map. Diagonalizing the shape operator makes
the stationary equation a relation between its two principal curvatures.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3}

/-- The entries of dn in an orthonormal tangent frame of the normal graph. -/
@[expose] noncomputable def normalMatrix (φ ν : Plane → E3) (b : Frame) : Mat₂ :=
  Matrix.of fun i j => ⟪fderiv ℝ ν 0 (b i), fderiv ℝ φ 0 (b j)⟫

/-- A principal frame obtained from the moving normal in this graph. -/
theorem normal_chart.principal_frame (h : normal_chart S x n φ) (hν : ν 0 = n)
    (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0) :
    ∃ b : Frame, ∀ i j, i ≠ j → normalMatrix φ ν b i j = 0 := by
  let T := ((fderiv ℝ φ 0).adjoint.comp (fderiv ℝ ν 0)).toLinearMap
  have he (v w : Plane) : ⟪T v, w⟫ = ⟪fderiv ℝ ν 0 v, fderiv ℝ φ 0 w⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hn := norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero)
  have hs : T.IsSymmetric := by
    intro v w
    rw [real_inner_comm (T w), he, he]
    have hsym := h.2.2.1.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) v w
    rw [h.shape_identity hν hd ht, h.shape_identity hν hd ht] at hsym
    exact neg_injective (smul_left_injective ℝ hn hsym)
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  let b := hs.eigenvectorBasis hdim
  refine ⟨b, fun i j hij => ?_⟩
  rw [normalMatrix, Matrix.of_apply, ← he]
  have hT : T (b i) = (hs.eigenvalues hdim i : ℝ) • b i := hs.apply_eigenvectorBasis hdim i
  rw [hT, real_inner_smul_left, b.inner_eq_zero hij, mul_zero]

private theorem matrix_factorization (T : E3 × E3 →L[ℝ] E3) (D V H : Plane →L[ℝ] E3)
    (J : Plane →L[ℝ] Plane) (b : Frame)
    (h : ∀ v, T (D v, H (J v)) = V v) :
    let A : Mat₂ := Matrix.of fun i j => ⟪V (b i), D (b j)⟫
    let B : Mat₂ := Matrix.of fun i j => -⟪T (D (b i), 0), D (b j)⟫
    let C : Mat₂ := Matrix.of fun i j => ⟪T (0, H (b i)), D (b j)⟫
    (B + A).det = J.det * C.det := by
  intro A B C
  let M := LinearMap.toMatrix b.toBasis b.toBasis J.toLinearMap
  have he (i j : Fin 2) : (B + A) i j = ⟪T (0, H (J (b i))), D (b j)⟫ := by
    rw [Matrix.add_apply, show A i j = _ from Matrix.of_apply _ i j,
      show B i j = _ from Matrix.of_apply _ i j, ← h]
    rw [show (D (b i), H (J (b i))) = (D (b i), 0) + (0, H (J (b i))) by simp,
      map_add, inner_add_left, neg_add_cancel_left]
  have hM : B + A = M.transpose * C := by
    ext i j
    rw [he, Matrix.mul_apply]
    let L := (T.comp (ContinuousLinearMap.inr ℝ E3 E3)).comp H
    change ⟪L (J (b i)), D (b j)⟫ = _
    have hs := congrArg (fun v => ⟪L v, D (b j)⟫) (b.toBasis.sum_repr (J (b i)))
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, show M k i = _ from LinearMap.toMatrix_apply _ _ _ _ _]
    rfl
  rw [hM, Matrix.det_mul, Matrix.det_transpose]
  unfold M
  rw [LinearMap.det_toMatrix]

private theorem abs_det_bounded {A : Mat₂} {M : ℝ} (h : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ 2 * M ^ 2 := by
  rw [Matrix.det_fin_two, two_mul, sq]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (h 0 0) (h 1 1) (abs_nonneg _) ((abs_nonneg _).trans (h 0 0))
  · rw [abs_mul]
    exact mul_le_mul (h 0 1) (h 1 0) (abs_nonneg _) ((abs_nonneg _).trans (h 0 1))


/-- Lower bound on the angular Jacobian given the chain rule identity and the shape bound. -/
theorem matrix_area_bound (T : E3 × E3 →L[ℝ] E3) (D V H : Plane →L[ℝ] E3)
    (J : Plane →L[ℝ] Plane) (b : Frame) {L c C : ℝ} (hc : 0 < c)
    (hd : ∀ i, ‖D (b i)‖ = 1) (ht : ‖T‖ ≤ L) (hh : ‖H‖ ≤ 2)
    (he : ∀ v, T (D v, H (J v)) = V v) :
    let A : Mat₂ := Matrix.of fun i j => ⟪V (b i), D (b j)⟫
    A.det ≤ C - c * (∑ i, ∑ j, A i j ^ 2) →
    c / 2 * (∑ i, ∑ j, A i j ^ 2) - (C + (1 / 2 + 1 / (2 * c)) * (4 * L ^ 2)) ≤
      2 * (L * 2) ^ 2 * |J.det| := by
  intro A hA
  let B : Mat₂ := Matrix.of fun i j => -⟪T (D (b i), 0), D (b j)⟫
  let M : Mat₂ := Matrix.of fun i j => ⟪T (0, H (b i)), D (b j)⟫
  have hB (i j) : B i j ^ 2 ≤ L ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [show B i j = _ from Matrix.of_apply _ i j, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hd, mul_one]
    have h := T.le_of_opNorm_le ht (D (b i), 0)
    rw [Prod.norm_def, hd, norm_zero, max_eq_left zero_le_one, mul_one] at h
    exact h.trans (le_abs_self _)
  have hsum : ∑ i, ∑ j, B i j ^ 2 ≤ 4 * L ^ 2 := by
    simp only [Fin.sum_univ_two]
    linarith only [hB 0 0, hB 0 1, hB 1 0, hB 1 1]
  have hM : |M.det| ≤ 2 * (L * 2) ^ 2 := by
    apply abs_det_bounded
    intro i j
    change |⟪T (0, H (b i)), D (b j)⟫| ≤ L * 2
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hd, mul_one]
    refine (T.le_of_opNorm_le ht _).trans (mul_le_mul_of_nonneg_left ?_
      ((norm_nonneg _).trans ht))
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    simpa only [b.orthonormal.norm_eq_one, mul_one] using H.le_of_opNorm_le hh (b i)
  have heq : (B + A).det = J.det * M.det := matrix_factorization T D V H J b he
  have hpos : 0 ≤ (1 : ℝ) / 2 + 1 / (2 * c) := by positivity
  calc
    _ ≤ -(B + A).det := by
      linarith only [det_add_le_of_pos A B hc, hA, mul_le_mul_of_nonneg_left hsum hpos]
    _ ≤ |(B + A).det| := neg_le_abs _
    _ ≤ _ := by
      rw [heq, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)

variable {G : E3 → E3 → ℝ} {m M H L : ℝ}

/-- Obtain the shape bound in a principal frame from punctured stationarity. -/
theorem stationary_shape_bound
    (hs : embedded_surface S) (h : normal_chart S x n φ) (hx : x ∈ ball (0 : E3) 1)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (hm : 0 < m)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ v, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hH : |mixedNormalTrace G x n| ≤ H) :
    ∃ b : Frame, let A := normalMatrix φ ν b
      A.det ≤ H ^ 2 / (2 * m ^ 2) - m / (2 * M) * (∑ i, ∑ j, A i j ^ 2) := by
  obtain ⟨b, he⟩ := h.principal_frame hν hd ht
  let A := normalMatrix φ ν b
  let e := fderiv ℝ φ 0 ∘ b
  let P := frameHessian (G x) n e
  have h01 : A 0 1 = 0 := he _ _ (by decide)
  have h10 : A 1 0 = 0 := he _ _ (by decide)
  have htr : (P * A).trace = -mixedNormalTrace G x n :=
    stationary_trace_of_moving_normal hm hb hh hg hs hstat h hx hν hd ht b
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_zero,
    zero_add, add_zero] at htr
  obtain ⟨i, hi, hplane⟩ := h.2.2.2.2.2.1
  have hp (j) : m ≤ P j j ∧ P j j ≤ M := by
    have hu : ‖e j‖ = 1 := by rw [show e j = i (b j) from hi _, i.norm_map,
      b.orthonormal.norm_eq_one]
    have ht' : ⟪n, e j⟫ = 0 := (hplane _).mpr ⟨b j, (hi _).symm⟩
    simpa only [P, frameHessian, Matrix.of_apply, hu, one_pow, mul_one] using hP _ ht'
  exact ⟨b, det_le_of_stationarity A P h01 h10 hm (hp 0).1 (hp 0).2
    (hp 1).1 (hp 1).2 htr hH⟩

end RemovableSingularityLean.FiniteGenus
