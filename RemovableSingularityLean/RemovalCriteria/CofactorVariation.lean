/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WulffTest
public import RemovableSingularityLean.Foundations.Flow
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cofactor transport and first variation in Euclidean coordinates

§2. In an orthonormal frame, transport a unit normal
by the transpose of the adjugate. Its norm is the area factor. Combining
this with homogeneity allows differentiation before normalization.
The measure-level argument recovers the punctured test and hence the
power bound of §3, conditional on joint C¹ flow regularity
and the static area formula. The spatial variational equation, unit
normal selection, integrability and energy derivative are proved here.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "End₃" => E →L[ℝ] E
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {G : E → E → ℝ} {Y : E → E} {x n : E} {A L : End₃}

/-- The spatial differential in the Euclidean orthonormal frame. -/
@[expose] noncomputable def spatialMatrix (A : End₃) : Mat₃ :=
  Matrix.of fun i j => ⟪b₃ i, A (b₃ j)⟫

/-- The image of an oriented area vector, with no division by the determinant. -/
@[expose] noncomputable def cofactorNormal (A : End₃) (n : E) : E :=
  ∑ i, (∑ j, (spatialMatrix A).adjugate j i * ⟪b₃ j, n⟫) • b₃ i

theorem spatialMatrix_id : spatialMatrix (ContinuousLinearMap.id ℝ E) = 1 := by
  ext i j
  exact (orthonormal_iff_ite.mp (b₃).orthonormal i j).trans Matrix.one_apply.symm

theorem cofactorNormal_id (n : E) :
    cofactorNormal (ContinuousLinearMap.id ℝ E) n = n := by
  rw [cofactorNormal, spatialMatrix_id, Matrix.adjugate_one]
  simpa only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using (b₃).sum_repr' n

theorem cofactorNormal_neg (A : End₃) (n : E) :
    cofactorNormal A (-n) = -cofactorNormal A n := by
  simp only [cofactorNormal, inner_neg_right, mul_neg, Finset.sum_neg_distrib, neg_smul]

private theorem cofactorNormal_pair_basis (A : End₃) (n : E) (k : Fin 3) :
    ⟪cofactorNormal A n, A (b₃ k)⟫ = (spatialMatrix A).det * ⟪n, b₃ k⟫ := by
  let M := spatialMatrix A
  rw [cofactorNormal, sum_inner]
  simp only [real_inner_smul_left, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (M.adjugate * M) j k * ⟪b₃ j, n⟫ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ =>
        mul_right_comm (M.adjugate j i) ⟪b₃ j, n⟫ (M i k)
    _ = _ := by
      rw [Matrix.adjugate_mul, real_inner_comm (b₃ k) n]
      simp [Matrix.one_apply, M]

/-- Pairing with a transported vector gives the signed volume factor.
In particular tangency is preserved. -/
theorem cofactorNormal_pair (A : End₃) (n v : E) :
    ⟪cofactorNormal A n, A v⟫ = (spatialMatrix A).det * ⟪n, v⟫ := by
  rw [← (b₃).sum_repr' v, map_sum, inner_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_smul_right, real_inner_smul_right, cofactorNormal_pair_basis]
  ring

theorem cofactorNormal_ne_zero (ha : (spatialMatrix A).det ≠ 0) (hn : ‖n‖ = 1) :
    cofactorNormal A n ≠ 0 := by
  intro h
  have he := cofactorNormal_pair A n n
  rw [h, inner_zero_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at he
  exact ha he.symm

/-- Exact area factor and normal density, for either orientation. -/
theorem cofactor_energy_eq (hh : ∀ (v : E) (t : ℝ), G x (t • v) = |t| * G x v)
    (ha : (spatialMatrix A).det ≠ 0) (hn : ‖n‖ = 1) :
    let q := cofactorNormal A n
    let N := ‖q‖⁻¹ • q
    ‖N‖ = 1 ∧ (∀ v, ⟪n, v⟫ = 0 → ⟪N, A v⟫ = 0) ∧
    G x q = ‖q‖ * G x N ∧ G x q = ‖q‖ * G x (-N) := by
  intro q N
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (cofactorNormal_ne_zero ha hn)
  have he : G x q = ‖q‖ * G x N := by
    calc
      _ = G x (‖q‖ • N) := by unfold N; rw [smul_inv_smul₀ hq.ne']
      _ = _ := by rw [hh, abs_of_pos hq]
  refine ⟨?_, ?_, he, ?_⟩
  · rw [show N = ‖q‖⁻¹ • q from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hq.ne']
  · intro v hv
    unfold N q
    rw [real_inner_smul_left, cofactorNormal_pair, hv, mul_zero, mul_zero]
  · rw [← neg_one_smul ℝ N, hh, abs_neg, abs_one, one_mul]
    exact he

private theorem hasDerivAt_adjugate_entry {M : ℝ → Mat₃} {N : Mat₃} (hm : M 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => M t i j) (N i j) 0) (i j : Fin 3) :
    HasDerivAt (fun t => (M t).adjugate i j)
      ((if i = j then N.trace else 0) - N i j) 0 := by
  let r := j.succAbove
  let s := i.succAbove
  have h := (((hd (r 0) (s 0)).fun_mul (hd (r 1) (s 1))).fun_sub
    ((hd (r 0) (s 1)).fun_mul (hd (r 1) (s 0)))).const_mul ((-1 : ℝ) ^ (j + i : ℕ))
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Matrix.submatrix_apply]
  convert h using 1
  simp only [hm, r, s, Matrix.one_apply, Matrix.trace_fin_three]
  fin_cases i <;> fin_cases j <;> simp [Fin.succAbove, Fin.lt_def] <;> ring

/-- Smoothness in both the deformation gradient and the original normal,
including at singular matrices. -/
theorem contDiff_cofactorNormal :
    ContDiff ℝ 1 (fun p : End₃ × E => cofactorNormal p.1 p.2) := by
  have hm (i j : Fin 3) : ContDiff ℝ 1 (fun p : End₃ × E => spatialMatrix p.1 i j) :=
    contDiff_const.inner ℝ (contDiff_fst.clm_apply contDiff_const)
  have hc (i j : Fin 3) :
      ContDiff ℝ 1 (fun p : End₃ × E => (spatialMatrix p.1).adjugate i j) := by
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
      Matrix.submatrix_apply]
    exact contDiff_const.mul (((hm _ _).mul (hm _ _)).sub ((hm _ _).mul (hm _ _)))
  exact ContDiff.sum fun i _ =>
    (ContDiff.sum fun j _ => (hc j i).mul (contDiff_const.inner ℝ contDiff_snd)).smul_const (b₃ i)

/-- The infinitesimal cofactor acting on n, in the coordinates of the first variation. -/
@[expose] noncomputable def cofactorRate (L : End₃) (n : E) : E :=
  ∑ i, ((spatialMatrix L).trace * ⟪b₃ i, n⟫ - ⟪n, L (b₃ i)⟫) • b₃ i

theorem hasDerivAt_cofactorNormal {F : ℝ → End₃}
    (h₀ : F 0 = ContinuousLinearMap.id ℝ E) (hd : HasDerivAt F L 0) (n : E) :
    HasDerivAt (fun t => cofactorNormal (F t) n) (cofactorRate L n) 0 := by
  have he (i j : Fin 3) :
      HasDerivAt (fun t => spatialMatrix (F t) i j) (spatialMatrix L i j) 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) (b₃ i)).inner ℝ
      (hd.clm_apply (hasDerivAt_const _ (b₃ j)))
    simp only [map_zero, add_zero, inner_zero_left] at hh
    exact hh
  have hm : spatialMatrix (F 0) = 1 := by rw [h₀, spatialMatrix_id]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.smul_const ?_ (b₃ i)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_adjugate_entry (M := fun t => spatialMatrix (F t)) hm he j i).mul_const ⟪b₃ j, n⟫
  convert h using 1
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [← (b₃).sum_inner_mul_inner n (L (b₃ i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (b₃ j) n, mul_comm]
  rfl

theorem cofactorRate_pair (L : End₃) (n w : E) :
    ⟪cofactorRate L n, w⟫ = (spatialMatrix L).trace * ⟪n, w⟫ - ⟪n, L w⟫ := by
  rw [cofactorRate, sum_inner]
  simp only [real_inner_smul_left, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [← (b₃).sum_inner_mul_inner n w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm n (b₃ i), mul_assoc]
  · conv => rhs; rw [← (b₃).sum_repr' w, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_smul_right, mul_comm]

private theorem split_energy_differential
    (hd : DifferentiableAt ℝ (Function.uncurry G) (x, n)) (v w : E) :
    fderiv ℝ (Function.uncurry G) (x, n) (v, w) =
      fderiv ℝ (fun y => G y n) x v + fderiv ℝ (G x) n w := by
  let T := fderiv ℝ (Function.uncurry G) (x, n)
  have h₁ : HasFDerivAt (fun y => G y n) (T.comp (ContinuousLinearMap.inl ℝ E E)) x := by
    have ht := hd.hasFDerivAt.comp (g := Function.uncurry G)
        x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x n)
    exact ht
  have h₂ : HasFDerivAt (G x) (T.comp (ContinuousLinearMap.inr ℝ E E)) n := by
    have ht := hd.hasFDerivAt.comp (g := Function.uncurry G)
        n (hasFDerivAt_prodMk_right (𝕜 := ℝ) x n)
    exact ht
  rw [h₁.fderiv, h₂.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  rfl

private theorem cofactorRate_energy
    (hh : ∀ (v : E) (t : ℝ), G x (t • v) = |t| * G x v)
    (hd : DifferentiableAt ℝ (G x) n) (L : End₃) :
    fderiv ℝ (G x) n (cofactorRate L n) = anisotropicContraction G x n L := by
  have he : ⟪gradient (G x) n, n⟫ = G x n := by
    rw [inner_gradient_left]
    have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hh, abs_of_pos ht, smul_eq_mul]
  rw [← inner_gradient_left, real_inner_comm (cofactorRate L n), cofactorRate_pair,
    real_inner_comm (gradient (G x) n), he, mul_comm, anisotropicContraction]
  rfl

/-- Pulled-back area integrand of a Euclidean deformation. -/
@[expose] noncomputable def cofactorDensity (G : E → E → ℝ)
    (Φ : ℝ → E → E) (t : ℝ) (x n : E) : ℝ :=
  G (Φ t x) (cofactorNormal (fderiv ℝ (Φ t) x) n)

variable {Φ : ℝ → E → E}

theorem cofactorDensity_zero (h₀ : Φ 0 = id) (G : E → E → ℝ) (x n : E) :
    cofactorDensity G Φ 0 x n = G x n := by
  rw [cofactorDensity, h₀, id_eq, fderiv_id, cofactorNormal_id]

theorem cofactorDensity_neg (t : ℝ) (hh : ∀ z, G (Φ t x) (-z) = G (Φ t x) z) :
    cofactorDensity G Φ t x (-n) = cofactorDensity G Φ t x n := by
  rw [cofactorDensity, cofactorDensity, cofactorNormal_neg, hh]

/-- At the identity only the velocities of the position and its spatial
differential enter. This applies to flows and to affine-in-time deformations. -/
theorem hasDerivAt_cofactorDensity
    (hh : ∀ (v : E) (t : ℝ), G x (t • v) = |t| * G x v)
    (hd : DifferentiableAt ℝ (Function.uncurry G) (x, n))
    (h₀ : Φ 0 = id) (hΦ : HasDerivAt (fun t => Φ t x) (Y x) 0)
    (hD : HasDerivAt (fun t => fderiv ℝ (Φ t) x) (fderiv ℝ Y x) 0) :
    HasDerivAt (fun t => cofactorDensity G Φ t x n) (firstVariationDensity G Y x n) 0 := by
  have h₁ : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ E := by rw [h₀, fderiv_id]
  have hq := hΦ.prodMk (hasDerivAt_cofactorNormal h₁ hD n)
  let q := fun t => (Φ t x, cofactorNormal (fderiv ℝ (Φ t) x) n)
  have hq₀ : q 0 = (x, n) := by
    unfold q
    rw [h₁, cofactorNormal_id, h₀, id_eq]
  have hg : DifferentiableAt ℝ (Function.uncurry G) (q 0) := by rwa [hq₀]
  have hf := hg.hasFDerivAt.comp_hasDerivAt (f := q) 0 hq
  have hn : DifferentiableAt ℝ (G x) n :=
    hd.comp n (hasFDerivAt_prodMk_right (𝕜 := ℝ) x n).differentiableAt
  rw [hq₀, split_energy_differential hd, cofactorRate_energy hh hn,
    ← firstVariationDensity_eq_contraction] at hf
  exact hf

/-- Reversing the selected unit normal has no effect on the first variation. -/
theorem firstVariationDensity_neg_normal
    (he : ∀ᶠ y in 𝓝 x, ∀ v, G y (-v) = G y v) (Y : E → E) (n : E) :
    firstVariationDensity G Y x (-n) = firstVariationDensity G Y x n := by
  have he' : (fun y => G y (-n)) =ᶠ[𝓝 x] fun y => G y n :=
    he.mono fun _ hy => hy n
  have hd : fderiv ℝ (G x) (-n) = -fderiv ℝ (G x) n := by
    have h := fderiv_comp_smul (f := G x) (x := n) (-1 : ℝ)
    simp only [neg_one_smul, he.self_of_nhds] at h
    rw [h, neg_neg]
  rw [firstVariationDensity_eq_contraction, firstVariationDensity_eq_contraction, he'.fderiv_eq]
  simp only [anisotropicContraction, he.self_of_nhds, gradient, hd, map_neg, inner_neg_left,
    inner_neg_right, neg_neg]

open scoped Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E)
local notation "B" => ball (0 : E) 1
local notation "J₃" => E × (End₃ × E)

variable {δ : ℝ} {K W S : Set E} {ν : E → E}

private theorem continuous_spatialDet : Continuous (fun A : End₃ => (spatialMatrix A).det) := by
  have hm (i j : Fin 3) : Continuous (fun A : End₃ => spatialMatrix A i j) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  simp only [Matrix.det_fin_three]
  fun_prop

/-- On one interval around zero the whole window stays inside the chart
and the spatial differential remains nonsingular. -/
theorem exists_regular_flow_interval (h₀ : Φ 0 = id) (hδ : 0 < δ)
    (hk : IsCompact K) (hb : K ⊆ B)
    (hc : ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ K)) :
    ∃ r : ℝ, 0 < r ∧ Icc (-r) r ⊆ Ioo (-δ) δ ∧
      ∀ t ∈ Icc (-r) r, ∀ x ∈ K,
        Φ t x ∈ B ∧ (spatialMatrix (fderiv ℝ (Φ t) x)).det ≠ 0 := by
  let D := fun p : ℝ × E => (Φ p.1 p.2, (spatialMatrix (fderiv ℝ (Φ p.1) p.2)).det)
  have hc' : ContinuousOn D (Ioo (-δ) δ ×ˢ K) :=
    hc.fst.prodMk (continuous_spatialDet.comp_continuousOn hc.snd)
  obtain ⟨O, ho, he⟩ := _root_.continuousOn_iff'.mp hc' _
    (isOpen_ball.prod (isOpen_compl_singleton (X := ℝ) (x := 0)))
  have ht : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hs : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t, x⟩ ⟨(rfl : t = 0), hx⟩
    suffices h : (0, x) ∈ O ∩ (Ioo (-δ) δ ×ˢ K) from h.1
    rw [← he]
    refine ⟨?_, ht, hx⟩
    change Φ 0 x ∈ B ∧ (spatialMatrix (fderiv ℝ (Φ 0) x)).det ≠ 0
    rw [h₀, id_eq, fderiv_id, spatialMatrix_id, Matrix.det_one]
    exact ⟨hb hx, one_ne_zero⟩
  obtain ⟨U, V, hu, _, hu₀, hv, huvo⟩ := generalized_tube_lemma isCompact_singleton hk ho hs
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hu.mem_nhds (hu₀ (mem_singleton _))) (isOpen_Ioo.mem_nhds ht))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hr'
  refine ⟨r, hr, hr'.trans inter_subset_right, fun t ht' x hx => ?_⟩
  have he' : (t, x) ∈ O ∩ (Ioo (-δ) δ ×ˢ K) :=
    ⟨huvo ⟨(hr' ht').1, hv hx⟩, (hr' ht').2, hx⟩
  rw [← he] at he'
  exact he'.1

private theorem flow_deriv
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (x : E) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    HasDerivAt (fun t => Φ t x) (Y (Φ t x)) t :=
  hasDerivAt_iff_hasFDerivAt.mpr
    (((hf x t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)).hasFDerivAt)

private theorem spatial_regular_of_contDiffOn
    (hc : ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioo (-δ) δ ×ˢ univ)) :
    (∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t)) ∧
    ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ) := by
  have ha (p : ℝ × E) (hp : p.1 ∈ Ioo (-δ) δ) :
      ContDiffAt ℝ 1 (Function.uncurry Φ) p :=
    hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  refine ⟨fun t ht => contDiff_iff_contDiffAt.mpr fun x => ?_, hc.continuousOn.prodMk ?_⟩
  · exact (ha (t,x) ht).comp (f := fun z => (t,z)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  · have hh : ContinuousOn (fderiv ℝ (Function.uncurry Φ)) (Ioo (-δ) δ ×ˢ univ) :=
      fun p hp => ((ha p hp.1).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    refine (hh.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_
    intro p hp
    have h := (ha p hp.1).differentiableAt one_ne_zero
    exact (h.hasFDerivAt.comp (f := fun z => (p.1, z)) p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv

/-- The spatial variational equation follows by differentiating the
integrated trajectory equation. It requires no second derivatives. -/
theorem hasDerivAt_spatial_flow (hY : ContDiff ℝ 1 Y) (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hφ : ∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t))
    (hj : ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ)) (x : E) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
    HasDerivAt (fun t => fderiv ℝ (Φ t) x)
      ((fderiv ℝ Y (Φ t x)).comp (fderiv ℝ (Φ t) x)) t := by
  let I := Ioo (-δ) δ
  let F := fun (y : E) (s : ℝ) => Y (Φ s y)
  let D := fun (y : E) (s : ℝ) => fderiv ℝ (fun z => F z s) y
  have h₀' : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hI {s} (hs : s ∈ I) : uIcc 0 s ⊆ I := ordConnected_Ioo.uIcc_subset h₀' hs
  have hcomp (y : E) (s : ℝ) (hs : s ∈ I) :
      D y s = (fderiv ℝ Y (Φ s y)).comp (fderiv ℝ (Φ s) y) :=
    fderiv_comp y (hY.differentiable one_ne_zero _) ((hφ _ hs).differentiable one_ne_zero y)
  have hc := hj.comp (s := (univ : Set E) ×ˢ I) continuous_swap.continuousOn
    (fun p hp => ⟨hp.2, hp.1⟩)
  have hF : ContinuousOn (Function.uncurry F) (univ ×ˢ I) :=
    hY.continuous.comp_continuousOn hc.fst
  have hD : ContinuousOn (Function.uncurry D) (univ ×ˢ I) :=
    (((hY.continuous_fderiv one_ne_zero).comp_continuousOn hc.fst).clm_comp hc.snd).congr
      (fun p hp => hcomp _ _ hp.2)
  have he (s : ℝ) (hs : s ∈ I) :
      fderiv ℝ (Φ s) x = ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..s, D x u := by
    have hex : Φ s = fun y => y + ∫ u in (0 : ℝ)..s, F y u := by
      funext y
      have hFy : ContinuousOn (F y) (uIcc 0 s) :=
        hF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hu => ⟨mem_univ _, hI hs hu⟩)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Φ u y)
        (fun u hu => flow_deriv hf y (hI hs hu)) hFy.intervalIntegrable, h₀, id_eq]
      abel
    have hsub := prod_mono (Subset.refl (univ : Set E)) (hI hs)
    have hder := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (f := F) (𝕜 := ℝ) (μ := volume) (x₀ := x) univ_mem (hF.mono hsub)
      (fun u hu => (hY.differentiable one_ne_zero |>.comp
        ((hφ _ (hI hs hu)).differentiable one_ne_zero)).differentiableOn) (hD.mono hsub)
    rw [hex]
    exact ((hasFDerivAt_id x).add hder).fderiv
  have hDx : ContinuousOn (D x) I :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨mem_univ _, hu⟩)
  have hdt := intervalIntegral.integral_hasDerivAt_right
    (hDx.mono (hI ht)).intervalIntegrable (hDx.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hDx.continuousAt (isOpen_Ioo.mem_nhds ht))
  rw [← hcomp x t ht]
  exact (hdt.const_add (ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) he)

private theorem measurable_normal_restrict {μ : Measure E} {C : Set (E × E)}
    (hs : MeasurableSet S) (hc : MeasurableSet C)
    (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    {f : E × E → ℝ} (hf : ContinuousOn f C) :
    AEStronglyMeasurable (fun x => f (x, ν x)) (μ.restrict S) := by
  classical
  have hm := (hf.measurable_piecewise (g := fun _ => 0) continuousOn_const hc).comp
    (measurable_id.prodMk hν)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact piecewise_eq_of_mem _ _ _ (hn x hx)

/-- Restricting to the compact set of base points and all normal directions
supplies a uniform bound without any continuity of the normal selection. -/
private theorem differentiate_compact_integral {μ : Measure E} {C : Set (E × E)}
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hc : IsCompact C)
    (hν : Measurable ν) (hn : ∀ x ∈ S, (x, ν x) ∈ C)
    {F D : ℝ → E × E → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ C))
    (hd : ContinuousOn (Function.uncurry D) (Icc (-r) r ×ˢ C))
    (he : ∀ t ∈ Icc (-r) r, ∀ p ∈ C, HasDerivAt (fun t => F t p) (D t p) t) :
    IntegrableOn (fun x => D 0 (x, ν x)) S μ ∧
    HasDerivAt (fun t => ∫ x in S, F t (x, ν x) ∂μ) (∫ x in S, D 0 (x, ν x) ∂μ) 0 := by
  let I := Icc (-r) r
  have ht : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have ht₀ := mem_of_mem_nhds ht
  have hslice {F : ℝ → E × E → ℝ} (h : ContinuousOn (Function.uncurry F) (I ×ˢ C))
      {t} (ht' : t ∈ I) : ContinuousOn (F t) C :=
    h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht', hx⟩)
  have hm {t} (ht' : t ∈ I) :=
    measurable_normal_restrict (μ := μ) hs hc.measurableSet hν hn (hslice hf ht')
  obtain ⟨B₀, hB₀⟩ := hc.exists_bound_of_continuousOn (hslice hf ht₀)
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hd
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => F t (x, ν x)) (F' := fun t x => D t (x, ν x)) (bound := fun _ => B₁)
    ht (eventually_of_mem ht fun _ ht' => hm ht') (IntegrableOn.of_bound hμ (hm ht₀) B₀ ?_)
    (measurable_normal_restrict hs hc.measurableSet hν hn (hslice hd ht₀)) ?_
    (integrableOn_const hμ.ne) ?_
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact hB₀ _ (hn x hx)
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact fun t ht' => hB₁ (t, x, ν x) ⟨ht', hn x hx⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact fun t ht' => he t ht' _ (hn x hx)

private noncomputable def transportedPair (u : J₃) : E × E :=
  (u.1, cofactorNormal u.2.1 u.2.2)

private theorem contDiff_transportedPair : ContDiff ℝ 1 transportedPair :=
  contDiff_fst.prodMk (contDiff_cofactorNormal.comp contDiff_snd)

private noncomputable def jetRate (Y : E → E) (u : J₃) : J₃ :=
  (Y u.1, (fderiv ℝ Y u.1).comp u.2.1, 0)

private theorem continuous_jetRate (hY : ContDiff ℝ 1 Y) : Continuous (jetRate Y) :=
  (hY.continuous.comp continuous_fst).prodMk
    ((((hY.continuous_fderiv one_ne_zero).comp continuous_fst).clm_comp
      (continuous_fst.comp continuous_snd)).prodMk continuous_const)

/-- First variation of the cofactor integral over a finite part of the
surface. Compactness gives domination on a common two-sided time interval. -/
theorem hasDerivAt_integral_cofactorDensity {μ : Measure E}
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hs : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν) (hn : ∀ x ∈ S, ‖ν x‖ = 1)
    (hk : IsCompact K) (hb : K ⊆ B) (hsk : S ⊆ K) (hY : ContDiff ℝ 1 Y)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hc : ContinuousOn (fun p : ℝ × E => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ K))
    (hv : ∀ x ∈ K, ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun t => fderiv ℝ (Φ t) x)
        ((fderiv ℝ Y (Φ t x)).comp (fderiv ℝ (Φ t) x)) t) :
    IntegrableOn (fun x => firstVariationDensity G Y x (ν x)) S μ ∧
    HasDerivAt (fun t => ∫ x in S, cofactorDensity G Φ t x (ν x) ∂μ)
      (∫ x in S, firstVariationDensity G Y x (ν x) ∂μ) 0 := by
  obtain ⟨r, hr, hri, hreg⟩ := exists_regular_flow_interval h₀ hδ hk hb hc
  let I := Icc (-r) r
  let C := K ×ˢ sphere (0 : E) 1
  let Z := fun (t : ℝ) (p : E × E) => (Φ t p.1, fderiv ℝ (Φ t) p.1, p.2)
  let H := Function.uncurry G ∘ transportedPair
  let D := fun (t : ℝ) (p : E × E) => fderiv ℝ H (Z t p) (jetRate Y (Z t p))
  let F := fun (t : ℝ) (p : E × E) => H (Z t p)
  have hz : ContinuousOn (Function.uncurry Z) (I ×ˢ C) := by
    have hu := hc.comp (s := I ×ˢ C)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hri hp.1, hp.2.1⟩)
    exact hu.fst.prodMk (hu.snd.prodMk (continuous_snd.comp continuous_snd).continuousOn)
  have hH (t) (ht : t ∈ I) (p) (hp : p ∈ C) : ContDiffAt ℝ 1 H (Z t p) := by
    obtain ⟨h₁, h₂⟩ := hreg t ht p.1 hp.1
    have hn' : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    exact (hg _ h₁ _ (cofactorNormal_ne_zero h₂ hn')).comp
      (f := transportedPair) (Z t p) contDiff_transportedPair.contDiffAt
  have hcF : ContinuousOn (Function.uncurry F) (I ×ˢ C) :=
    fun p hp => (hH _ hp.1 _ hp.2).continuousAt.comp_continuousWithinAt
      (f := Function.uncurry Z) (hz p hp)
  have hcD : ContinuousOn (Function.uncurry D) (I ×ˢ C) := by
    intro p hp
    have h := (hH _ hp.1 _ hp.2).fderiv_right (m := 0) (by norm_num)
    exact (h.continuousAt.clm_apply (continuous_jetRate hY).continuousAt).comp_continuousWithinAt
      (f := Function.uncurry Z) (hz p hp)
  have he (t) (ht : t ∈ I) (p) (hp : p ∈ C) :
      HasDerivAt (fun t => F t p) (D t p) t := by
    have hd : HasDerivAt (fun t => Z t p) (jetRate Y (Z t p)) t :=
      (flow_deriv hf p.1 (hri ht)).prodMk
        ((hv _ hp.1 _ (hri ht)).prodMk (hasDerivAt_const _ p.2))
    exact ((hH t ht p hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun t => Z t p) t hd
  have hnC (x) (hx : x ∈ S) : (x, ν x) ∈ C :=
    ⟨hsk hx, by simpa only [Metric.mem_sphere, dist_zero_right] using hn x hx⟩
  have ht : (0 : ℝ) ∈ I := ⟨(neg_lt_zero.mpr hr).le, hr.le⟩
  have hD₀ : EqOn (fun x => D 0 (x, ν x)) (fun x => firstVariationDensity G Y x (ν x)) S := by
    intro x hx
    have h₁ : HasDerivAt (fun t => Φ t x) (Y x) 0 := by
      simpa only [h₀, id_eq] using flow_deriv hf x (hri ht)
    have h₂ : HasDerivAt (fun t => fderiv ℝ (Φ t) x) (fderiv ℝ Y x) 0 := by
      simpa only [h₀, id_eq, fderiv_id, ContinuousLinearMap.comp_id] using
        hv _ (hsk hx) _ (hri ht)
    have hg' := (hg _ (hb (hsk hx)) _ (norm_ne_zero_iff.mp
      (show ‖ν x‖ ≠ 0 by rw [hn x hx]; exact one_ne_zero))).differentiableAt one_ne_zero
    exact (he 0 ht _ (hnC _ hx)).unique
      (hasDerivAt_cofactorDensity (hh _ (hb (hsk hx))) hg' h₀ h₁ h₂)
  obtain ⟨hi, hd⟩ := differentiate_compact_integral hs hμ (hk.prod (isCompact_sphere _ _))
    hν hnC hr hcF hcD he
  rw [setIntegral_congr_fun hs hD₀] at hd
  exact ⟨hi.congr_fun hD₀ hs, hd⟩

/-- Unit normal to a local equation in a Euclidean chart. The choice need
not be continuous, even on a connected component. -/
@[expose] def euclideanUnitNormal (S : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∃ f : E → ℝ, defines_surface_at 1 f S x ∧
    ∀ v, fderiv ℝ f x v = 0 → ⟪n, v⟫ = 0

private theorem spatial_surjective (ha : (spatialMatrix A).det ≠ 0) : Function.Surjective A := by
  apply (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp
  intro v w h
  change A v = A w at h
  have he := cofactorNormal_pair A (v - w) (v - w)
  rw [map_sub, h, sub_self, inner_zero_right, real_inner_self_eq_norm_sq] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he.symm).resolve_left ha)))

private theorem ker_eq_euclidean {f g : E → ℝ} (hf : defines_surface_at 1 f S x)
    (hg : defines_surface_at 1 g S x) (hx : x ∈ S) (v : E) :
    fderiv ℝ f x v = 0 ↔ fderiv ℝ g x v = 0 := by
  have he : v ∈ (mfderiv I₃ 𝓘(ℝ, ℝ) f x).ker ↔ v ∈ (mfderiv I₃ 𝓘(ℝ, ℝ) g x).ker := by
    rw [hf.ker_eq hg hx]
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at he
  exact he

private theorem pullback_defines_surface {φ : E → E} {g : E → ℝ}
    (hi : Function.Injective φ) (hc : ContDiffAt ℝ 1 φ x)
    (ha : (spatialMatrix (fderiv ℝ φ x)).det ≠ 0)
    (hg : defines_surface_at 1 g (φ '' S) (φ x)) :
    defines_surface_at 1 (g ∘ φ) S x := by
  have hcg : ContDiffAt ℝ 1 g (φ x) := contMDiffAt_iff_contDiffAt.mp hg.1
  refine ⟨contMDiffAt_iff_contDiffAt.mpr (hcg.comp x hc), ?_, ?_⟩
  · intro h
    apply hg.2.1
    rw [mfderiv_eq_fderiv, fderiv_comp _ (hcg.differentiableAt one_ne_zero)
      (hc.differentiableAt one_ne_zero)] at h
    rw [mfderiv_eq_fderiv]
    ext v
    obtain ⟨w, hw⟩ := spatial_surjective ha v
    subst v
    exact DFunLike.congr_fun h w
  · filter_upwards [hc.continuousAt.eventually hg.2.2] with y hy
    exact (hi.mem_set_image).symm.trans hy

/-- The area-weighted value of every permitted target density is the same
cofactor integrand. This uses only the local defining equations, with either
sign for the target normal. -/
theorem cofactor_surface_density {φ : E → E} {a : ℝ} (hx : x ∈ S)
    (hn : euclideanUnitNormal S x n) (hi : Function.Injective φ)
    (hc : ContDiffAt ℝ 1 φ x) (ha : (spatialMatrix (fderiv ℝ φ x)).det ≠ 0)
    (hh : ∀ (v : E) (t : ℝ), G (φ x) (t • v) = |t| * G (φ x) v)
    (hd : surface_density (N := E) G (φ '' S) (φ x) a) :
    let q := cofactorNormal (fderiv ℝ φ x) n
    G (φ x) q = ‖q‖ * a := by
  obtain ⟨hn₁, f, hf, ho⟩ := hn
  obtain ⟨hy, g, m, hg, hm, hgm, rfl⟩ := hd
  obtain ⟨hN, hN', h₁, h₂⟩ := cofactor_energy_eq hh ha hn₁
  let q := cofactorNormal (fderiv ℝ φ x) n
  let N := ‖q‖⁻¹ • q
  have hN₀ : ∀ v : TangentSpace I₃ (φ x), mfderiv I₃ 𝓘(ℝ, ℝ) g (φ x) v = 0 →
      inner ℝ (N : TangentSpace I₃ (φ x)) v = 0 := by
    intro v hv
    rw [mfderiv_eq_fderiv] at hv
    obtain ⟨w, hw⟩ := spatial_surjective ha v
    subst v
    apply hN' w
    apply ho
    apply (ker_eq_euclidean hf (pullback_defines_surface hi hc ha hg) hx w).mpr
    have hg' : ContDiffAt ℝ 1 g (φ x) := contMDiffAt_iff_contDiffAt.mp hg.1
    rw [fderiv_comp _ (hg'.differentiableAt one_ne_zero) (hc.differentiableAt one_ne_zero)]
    exact hv
  have hN₁ := (norm_tangentSpace_vectorSpace (x := φ x) (v := N)).trans hN
  rcases hg.normal_eq_or_eq_neg hg hy hN₁ hm hN₀ hgm with rfl | rfl
  · exact h₁
  · exact h₂

/-- The area Jacobian on the original tangent plane, expressed through
an arbitrary choice of unit normal. -/
@[expose] noncomputable def cofactorJacobian (φ ν : E → E) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal ‖cofactorNormal (fderiv ℝ φ x) (ν x)‖

theorem measurable_cofactorJacobian {φ : E → E} (hc : ContDiff ℝ 1 φ) (hν : Measurable ν) :
    Measurable (cofactorJacobian φ ν) :=
  (contDiff_cofactorNormal.continuous.measurable.comp
    ((hc.continuous_fderiv one_ne_zero).measurable.prodMk hν)).norm.ennreal_ofReal

/-- An area formula for measures suffices for the energy identity. No choice
of normals or density for the image surface occurs in that formula. -/
theorem cofactor_energy_integral {φ : E → E} {a : ℝ}
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hs : MeasurableSet (S ∩ W)) (hν : Measurable ν)
    (hn : ∀ x ∈ S ∩ W, euclideanUnitNormal S x (ν x))
    (hi : Function.Injective φ) (hc : ContDiff ℝ 1 φ)
    (ha : ∀ x ∈ W, φ x ∈ B ∧ (spatialMatrix (fderiv ℝ φ x)).det ≠ 0)
    (hw : (φ '' S) ∩ W = φ '' (S ∩ W))
    (harea : Measure.map φ (((surfaceMeasure E).restrict (S ∩ W)).withDensity
      (cofactorJacobian φ ν)) = (surfaceMeasure E).restrict (φ '' (S ∩ W)))
    (he : has_energy (N := E) G (φ '' S) W a) :
    a = ∫ x in S ∩ W, G (φ x) (cofactorNormal (fderiv ℝ φ x) (ν x)) ∂(surfaceMeasure E) := by
  obtain ⟨_, d, hi', hd, rfl⟩ := he
  rw [← hw] at harea
  have hm := hi'.aestronglyMeasurable
  rw [← harea] at hm
  rw [← harea, integral_map hc.continuous.measurable.aemeasurable hm,
    integral_withDensity_eq_integral_toReal_smul (measurable_cofactorJacobian hc hν)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have hx' : φ x ∈ φ '' S ∩ W := hw.symm ▸ mem_image_of_mem φ hx
  rw [cofactorJacobian, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
  exact (cofactor_surface_density hx.1 (hn _ hx) hi hc.contDiffAt
    (ha _ hx.2).2 (hh _ (ha _ hx.2).1) (hd _ hx')).symm

local notation "P₀" => B \ {(0 : E)}

variable {l : ℝ}

private theorem area_of_local_energy {a : ℝ} (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hw : W ⊆ B) (he : has_energy (N := E) G S W a) :
    surfaceMeasure E (S ∩ W) < ∞ := by
  obtain ⟨hm, d, hi, hd, _⟩ := he
  have hc : IntegrableOn (fun _ => l) (S ∩ W) (surfaceMeasure E) := by
    refine Integrable.mono' hi aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hl.le]
    obtain ⟨_, _, m, _, hn, _, hdm⟩ := hd _ hx
    rw [hdm]
    rw [norm_tangentSpace_vectorSpace] at hn
    exact hb x (hw hx.2) m hn
  exact ((integrableOn_const_iff (C := l)).mp hc).resolve_left (eNorm_ne_zero.mpr hl.ne')

/-- The area hypothesis for the punctured Wulff test follows from H1 and
stationarity with the localized Hausdorff energy. -/
theorem punctured_area_lt_top_of_stationary (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hstat : stationary (N := E) G S P₀) (K : Set E)
    (hk : IsCompact K) (hsub : K ⊆ P₀) : (surfaceMeasure E).restrict S K < ∞ := by
  obtain ⟨W, ho, hw, hw', hc⟩ := exists_open_between_and_isCompact_closure hk
    (isOpen_ball.sdiff isClosed_singleton) hsub
  obtain ⟨a, he⟩ := variation_test.exists_has_energy hstat ho hc hw'
  rw [Measure.restrict_apply hk.measurableSet, inter_comm]
  exact lt_of_le_of_lt (measure_mono (inter_subset_inter (Subset.refl S) hw))
    (area_of_local_energy hl hb (subset_closure.trans (hw'.trans sdiff_subset)) he)

private theorem variation_outside_window (hsub : tsupport Y ⊆ W) (hx : x ∉ W) :
    firstVariationDensity G Y x n = 0 := by
  have h : Y =ᶠ[𝓝 x] fun _ => (0 : E) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsub h))
  rw [firstVariationDensity_eq_contraction, h.eq_of_nhds, h.fderiv_eq, map_zero,
    fderiv_const_apply]
  simp only [anisotropicContraction, zero_apply, inner_zero_right,
    Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

/-- The area formula required below concerns a pushforward of measures
only. In particular it quantifies over individual C¹ embeddings, with
no parameter, energy integrand or derivative of energy. -/
@[expose] def euclideanAreaFormula (S : Set E) (ν : E → E) : Prop :=
  ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ P₀ →
    ∀ φ : E → E, ContDiff ℝ 1 φ → Function.Injective φ →
    (∀ x ∈ W, (spatialMatrix (fderiv ℝ φ x)).det ≠ 0) →
      Measure.map φ (((surfaceMeasure E).restrict (S ∩ W)).withDensity
        (cofactorJacobian φ ν)) = (surfaceMeasure E).restrict (φ '' (S ∩ W))

/-- Joint C¹ regularity on the open time interval is the only additional
flow fact needed from ODE theory. -/
@[expose] def euclideanFlowRegularity (Y : E → E) : Prop :=
  ∀ (δ : ℝ) (Φ : ℝ → E → E), 0 < δ → Φ 0 = id →
    (∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ)) →
    ContDiffOn ℝ 1 (Function.uncurry Φ) (Ioo (-δ) δ ×ˢ univ)

/-- The punctured first-variation input of
`wulff_power_and_stationarity_of_unit_normals`, for the original normalized
surface measure and the identity position map. The two remaining geometric
inputs are a static area formula and regularity of ambient flows. -/
theorem punctured_firstVariation_of_stationary
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry G) (y, z))
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (hstat : stationary (N := E) G S P₀)
    (harea : euclideanAreaFormula S ν)
    (hflow : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ P₀ →
      euclideanFlowRegularity X)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) (hsub : tsupport Y ⊆ P₀) :
    Integrable (fun x => firstVariationDensity G Y x (ν x)) ((surfaceMeasure E).restrict S) ∧
      (∫ x, firstVariationDensity G Y x (ν x) ∂((surfaceMeasure E).restrict S)) = 0 := by
  obtain ⟨W, ho, hw, hw', hc⟩ := exists_open_between_and_isCompact_closure hk
    (isOpen_ball.sdiff isClosed_singleton) hsub
  have hY' := contMDiff_vectorSpace_iff_contDiff.mpr hY
  obtain ⟨δ, Φ, e, hδ, h₀, hf, he, hd⟩ := hstat Y hY' W ho hc hw' hw
  obtain ⟨hφ, hj⟩ := spatial_regular_of_contDiffOn (hflow Y hY hk hsub δ Φ hδ h₀ hf)
  have hv := hasDerivAt_spatial_flow hY hδ h₀ hf hφ hj
  have hj' := hj.mono (prod_mono (Subset.refl _) (subset_univ (closure W)))
  have he₀ := he 0 ⟨neg_lt_zero.mpr hδ, hδ⟩
  rw [h₀, image_id] at he₀
  have hwB : closure W ⊆ B := hw'.trans sdiff_subset
  have hμ := area_of_local_energy hl hb (subset_closure.trans hwB) he₀
  obtain ⟨hi, hder⟩ := hasDerivAt_integral_cofactorDensity hh hg he₀.1 hμ hν
    (fun x hx => (hn x hx.1).1) hc hwB (inter_subset_right.trans subset_closure)
    hY hδ h₀ hf hj' (fun x _ => hv x)
  obtain ⟨r, hr, hri, hreg⟩ := exists_regular_flow_interval h₀ hδ hc hwB hj'
  have heq : e =ᶠ[𝓝 0] fun t =>
      ∫ x in S ∩ W, cofactorDensity G Φ t x (ν x) ∂(surfaceMeasure E) := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
    have hu := hri ht
    have hi' := variation_flow_injective hY' h₀ hf hu
    have hreg' (x) (hx : x ∈ W) := hreg t ht x (subset_closure hx)
    exact cofactor_energy_integral hh he₀.1 hν (fun x hx => hn x hx.1) hi' (hφ _ hu)
      hreg' (variation_flow_inter hY' h₀ hf hw hu)
      (harea W ho hc hw' _ (hφ _ hu) hi' (fun x hx => (hreg' x hx).2)) (he t hu)
  have heq' := hder.unique (hd.congr_of_eventuallyEq heq.symm)
  have hz (x : E) (hx : x ∉ W) : firstVariationDensity G Y x (ν x) = 0 :=
    variation_outside_window hw hx
  have hext : ((surfaceMeasure E).restrict S).restrict W = (surfaceMeasure E).restrict (S ∩ W) := by
    rw [Measure.restrict_restrict ho.measurableSet, inter_comm]
  unfold IntegrableOn at hi
  rw [← hext] at hi heq'
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans heq'⟩

private theorem exists_local_unit_normal (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ (U : Set E) (m : E → E), IsOpen U ∧ x ∈ U ∧ Measurable m ∧
      ∀ y ∈ U, euclideanUnitNormal S y (m y) := by
  classical
  obtain ⟨f, hc, hne, hS⟩ := hs x hx
  have hc' : ContDiffAt ℝ 1 f x := (contMDiffAt_iff_contDiffAt.mp hc).of_le (by norm_num)
  have hg (y : E) (hy : ContDiffAt ℝ 1 f y) : ContinuousAt (gradient f) y :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      ((hy.fderiv_right (m := 0) (by norm_num)).continuousAt)
  have hg₀ : gradient f x ≠ 0 := by
    intro hz
    apply hne
    rw [mfderiv_eq_fderiv, ← toDual_gradient, hz, map_zero]
    ext v
    rfl
  have ht := ((hc'.eventually (by norm_num)).and ((hg x hc').eventually_ne hg₀)).and
    hS.eventually_nhds
  obtain ⟨U, hu, ho, hx'⟩ := _root_.mem_nhds_iff.mp ht
  let m := fun y => NormedSpace.normalize (gradient f y)
  have hm : ContinuousOn m U := by
    intro y hy
    obtain ⟨⟨hc₁, hne₁⟩, _⟩ := hu hy
    exact (((hg _ hc₁).norm.inv₀ (norm_ne_zero_iff.mpr hne₁)).smul
      (hg _ hc₁)).continuousWithinAt
  refine ⟨U, U.piecewise m (fun _ => 0), ho, hx',
    hm.measurable_piecewise continuousOn_const ho.measurableSet, ?_⟩
  intro y hy
  rw [piecewise_eq_of_mem _ _ _ hy]
  obtain ⟨⟨hc₁, hne₁⟩, he₁⟩ := hu hy
  refine ⟨NormedSpace.norm_normalize hne₁, f, ⟨contMDiffAt_iff_contDiffAt.mpr hc₁, ?_, he₁⟩, ?_⟩
  · intro hz
    rw [mfderiv_eq_fderiv] at hz
    apply hne₁
    have hz' : fderiv ℝ f y = 0 := by
      ext v
      exact DFunLike.congr_fun hz v
    rw [gradient, hz', map_zero]
  · intro v hv
    unfold m NormedSpace.normalize
    rw [real_inner_smul_left, inner_gradient_left, hv, mul_zero]

/-- Every Euclidean embedded surface admits a Borel unit normal selection.
Disjointify a countable subcover before choosing the signs, so orientability
is unnecessary. -/
theorem exists_measurable_unit_normal (hs : embedded_surface S) :
    ∃ ν : E → E, Measurable ν ∧ (∀ x, ‖ν x‖ = 1) ∧
      ∀ x ∈ S, euclideanUnitNormal S x (ν x) := by
  classical
  have he : ‖b₃ 0‖ = 1 := (b₃).orthonormal.norm_eq_one 0
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => b₃ 0, measurable_const, fun _ => he, fun _ hx => (notMem_empty _ hx).elim⟩
  let : Nonempty S := hS.to_subtype
  choose U m ho hu hm hn using fun x : S => exists_local_unit_normal hs x.2
  obtain ⟨a, ha⟩ := (IsLindelof.of_coe (s := S)).indexed_countable_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hu _⟩)
  let A := fun i => U (a i)
  have hmA : ∀ i, MeasurableSet (A i) := fun _ => (ho _).measurableSet
  obtain ⟨ν, hν, hv⟩ := exists_measurable_piecewise (disjointed A)
    (MeasurableSet.disjointed hmA) (fun i => m (a i)) (fun _ => hm _)
    (fun i j hij _ hx => (Set.disjoint_left.mp (disjoint_disjointed A hij) hx.1 hx.2).elim)
  let T := ⋃ i, A i
  have hn' (x) (hx : x ∈ T) : euclideanUnitNormal S x (ν x) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, disjointed A i by
      rw [iUnion_disjointed]; exact hx)
    rw [hv i hi]
    exact hn _ _ (disjointed_le A i hi)
  refine ⟨T.piecewise ν (fun _ => b₃ 0), hν.piecewise (MeasurableSet.iUnion hmA)
    measurable_const, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ T
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact (hn' _ hx).1
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact he
  · intro x hx
    rw [piecewise_eq_of_mem _ _ _ (ha hx)]
    exact hn' _ (ha hx)

private theorem measurable_density_at_positions {P : E → E}
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hP : Measurable P) (hP' : ∀ x, P x ∈ B) (hν : Measurable ν) (hn : ∀ x, ‖ν x‖ = 1) :
    Measurable (fun x => G (P x) (ν x)) := by
  classical
  let C := B ×ˢ ({0} : Set E)ᶜ
  have hc : ContinuousOn (Function.uncurry G) C :=
    fun p hp => (hg _ hp.1 _ hp.2).continuousAt.continuousWithinAt
  have hm : MeasurableSet C :=
    (isOpen_ball.prod isOpen_compl_singleton).measurableSet
  have ht := (hc.measurable_piecewise (g := fun _ => 0) continuousOn_const hm).comp
    (hP.prodMk hν)
  convert ht using 1
  funext x
  exact (piecewise_eq_of_mem C (Function.uncurry G) (fun _ => 0) (show (P x, ν x) ∈ C from
    ⟨hP' x, norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)⟩)).symm

/-- Power growth, monotonicity and first variation through the puncture
for the normalized Hausdorff measure on a Euclidean surface. The two
geometric inputs are the static area formula and joint C¹ flow regularity.
The exponents and scale precede the choice of integrand or surface. -/
theorem wulff_power_of_euclidean_stationary {U : ℝ} (hl : 0 < l) (hlu : l ≤ U) :
    ∃ σ t₀ : ℝ, 1 < σ ∧ σ < 2 ∧ 0 < t₀ ∧ 3 * t₀ * U < 1 ∧
    ∀ {G : E → E → ℝ},
      (∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z)) →
      (∀ y ∈ B, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U) →
      (∀ y ∈ B, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v) →
      (∀ y ∈ B, ∀ z, ‖z‖ = 1 →
        ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
        ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
        ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U) →
    ∀ {S : Set E}, S ⊆ P₀ → embedded_surface S → stationary (N := E) G S P₀ →
      (∀ ν : E → E, Measurable ν → (∀ x ∈ S, euclideanUnitNormal S x (ν x)) →
        euclideanAreaFormula S ν) →
      (∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ P₀ →
        euclideanFlowRegularity X) →
      ∃ ν : E → E, Measurable ν ∧ (∀ x, ‖ν x‖ = 1) ∧
      (∀ x ∈ S, euclideanUnitNormal S x (ν x)) ∧
      let V := (surfaceMeasure E).restrict S
      let ρ := wulffGauge (G 0)
      let g := fun x => G x (ν x)
      let K := wulffCutoffSlope 0 * U * V.real (ρ ⁻¹' Icc t₀ (2 * t₀))
      V (ρ ⁻¹' Icc t₀ (2 * t₀)) < ∞ ∧
      IntegrableOn g (ρ ⁻¹' Ioo 0 t₀) V ∧ V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
      MonotoneOn (fun s => s ^ (-σ) * ∫ x in ρ ⁻¹' Ioo 0 s, g x ∂V) (Ioo 0 t₀) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), V (ball 0 r \ {0}) < ∞ ∧
        V.real (ball 0 r \ {0}) ≤ ((t₀ / 2) ^ (-σ) * (K / σ) / l / l ^ σ) * r ^ σ) ∧
      ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ B →
        Integrable (fun x => firstVariationDensity G Y x (ν x)) V ∧
          (∫ x, firstVariationDensity G Y x (ν x) ∂V) = 0 := by
  classical
  obtain ⟨σ, t₀, hσ, hσ₂, ht₀, hu, hw⟩ := wulff_power_and_stationarity_of_unit_normals hl hlu
  refine ⟨σ, t₀, hσ, hσ₂, ht₀, hu, ?_⟩
  intro G hh hg hb ht hr S hs he hstat harea hflow
  obtain ⟨ν, hν, hn, hn'⟩ := exists_measurable_unit_normal he
  refine ⟨ν, hν, hn, hn', ?_⟩
  let V := (surfaceMeasure E).restrict S
  let ρ := wulffGauge (G 0)
  let P := (B).piecewise id (fun _ => 0)
  have hP : Measurable P := measurable_id.piecewise isOpen_ball.measurableSet measurable_const
  have hP' (x : E) : P x ∈ B := by
    by_cases hx : x ∈ B
    · rw [show P x = x from piecewise_eq_of_mem B id (fun _ => 0) hx]
      exact hx
    · rw [show P x = 0 from piecewise_eq_of_notMem _ _ _ hx]
      exact mem_ball_self zero_lt_one
  have hs' : ∀ᵐ x ∂V, x ∈ P₀ :=
    (ae_restrict_iff (isOpen_ball.sdiff isClosed_singleton).measurableSet).mpr
      (Eventually.of_forall fun _ hx => hs hx)
  have heq : P =ᵐ[V] id := hs'.mono fun _ hx => piecewise_eq_of_mem _ _ _ hx.1
  have hne : ∀ᵐ x ∂V, P x ≠ 0 := by
    filter_upwards [hs', heq] with x hx hx'
    rw [hx']
    exact hx.2
  have hb' (x) (hx : x ∈ B) (n) (hn : ‖n‖ = 1) : l ≤ G x n := (hb _ hx _ hn).1
  have hloc (A : Set E) (ha : IsCompact A) (ha' : A ⊆ P₀) : V (P ⁻¹' A) < ∞ := by
    rw [measure_congr (heq.preimage A)]
    exact punctured_area_lt_top_of_stationary hl hb' hstat A ha ha'
  have hv := punctured_firstVariation_of_stationary hl hb' hh
    (fun y hy z hz => (hg _ hy _ hz).of_le (by norm_num)) hν hn' hstat (harea _ hν hn') hflow
  have hV (Y : E → E) : (fun x => firstVariationDensity G Y (P x) (ν x)) =ᵐ[V]
      fun x => firstVariationDensity G Y x (ν x) :=
    heq.mono fun x hx => congrArg (fun y => firstVariationDensity G Y y (ν x)) hx
  obtain ⟨ha, hi, hfin, hm, hp, hz⟩ := hw hh hg hb ht hr hP hne hn
    (measurable_density_at_positions hg hP hP' hν hn) hloc
    (fun X hX hk hX' => by
      obtain ⟨hi', hz'⟩ := hv _ hX hk hX'
      exact ⟨hi'.congr (hV X).symm, (integral_congr_ae (hV X)).trans hz'⟩)
  have hρ : ρ ∘ P =ᵐ[V] ρ := heq.mono fun _ hx => congrArg ρ hx
  have hg' : (fun x => G (P x) (ν x)) =ᵐ[V] fun x => G x (ν x) :=
    heq.mono fun x hx => congrArg (fun y => G y (ν x)) hx
  refine ⟨(measure_congr (hρ.preimage _)).symm.trans_lt ha,
    (hi.congr_fun_ae (ae_restrict_of_ae hg')).congr_set_ae (hρ.preimage _).symm,
    (measure_congr (hρ.preimage _)).symm.trans_lt hfin, ?_, ?_, ?_⟩
  · have he' (s : ℝ) :
        (∫ x in (ρ ∘ P) ⁻¹' Ioo 0 s, G (P x) (ν x) ∂V) =
          ∫ x in ρ ⁻¹' Ioo 0 s, G x (ν x) ∂V := by
      rw [setIntegral_congr_set (hρ.preimage (Ioo 0 s))]
      exact integral_congr_ae (ae_restrict_of_ae hg')
    intro a ha' b hb₁ hab
    have h := hm ha' hb₁ hab
    dsimp only at h
    rw [he' a, he' b] at h
    exact h
  · filter_upwards [hp] with r h
    rw [measure_congr (heq.preimage _), measureReal_congr (heq.preimage _),
      measureReal_congr (hρ.preimage _)] at h
    exact h
  · intro Y hY hk hY'
    obtain ⟨hi', hz'⟩ := hz _ hY hk hY'
    exact ⟨hi'.congr (hV Y), (integral_congr_ae (hV Y)).symm.trans hz'⟩

end RemovableSingularityLean.RemovalCriteria
