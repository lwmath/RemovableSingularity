/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The area Jacobian of the inverse chart on a plane

§2. Complete orthonormal bases on the source plane and
its image by their respective unit normals. In these bases the differential
has an upper triangular block form, with final entry the reciprocal length
of the transformed normal.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace
open Module

noncomputable section

namespace RemovableSingularityLean.LocalGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem append_normal_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Submodule ℝ V} {n : V} (b : OrthonormalBasis ι ℝ P) (hn : ‖n‖ = 1)
    (hP : ∀ x : P, inner ℝ n (x : V) = 0) (hd : Fintype.card ι + 1 = finrank ℝ V) :
    ∃ c : OrthonormalBasis (ι ⊕ Unit) ℝ V,
      (∀ i, c (.inl i) = (b i : V)) ∧ c (.inr ()) = n := by
  let f : ι ⊕ Unit → V := Sum.elim (fun i => (b i : V)) (fun _ => n)
  have ho : Orthonormal ℝ f := by
    refine orthonormal_iff_ite.mpr ?_
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · simp only [Sum.inl.injEq]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm, hP]
    · simp only [f, Sum.elim_inr, Sum.elim_inl, hP, reduceCtorEq, ↓reduceIte]
    · simp only [f, Sum.elim_inr, real_inner_self_eq_norm_sq, hn, one_pow, ↓reduceIte]
  have hc : Fintype.card (ι ⊕ Unit) = finrank ℝ V := by
    simpa only [Fintype.card_sum, Fintype.card_unit] using hd
  let a := basisOfOrthonormalOfCardEqFinrank ho hc
  have ha : (a : (ι ⊕ Unit) → V) = f := coe_basisOfOrthonormalOfCardEqFinrank ho hc
  refine ⟨a.toOrthonormalBasis (by rw [ha]; exact ho), ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, ha]
  exact ⟨fun _ => rfl, rfl⟩

private theorem plane_normDet_factor {n : E3} {m : V} {L : E3 →L[ℝ] V}
    (hL : Function.Bijective L) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hortho : ∀ v, inner ℝ n v = 0 → inner ℝ m (L v) = 0) :
    L.toLinearMap.normDet = (L.toLinearMap.domRestrict (ℝ ∙ n)ᗮ).normDet *
      ‖inner ℝ m (L n)‖ := by
  let P := (ℝ ∙ n)ᗮ
  let T := L.toLinearMap.domRestrict P
  have hd : finrank ℝ P + 1 = finrank ℝ E3 := by
    have hn' : n ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    rw [add_comm, ← finrank_span_singleton (K := ℝ) hn']
    exact (ℝ ∙ n).finrank_add_finrank_orthogonal
  have hd' : finrank ℝ P + 1 = finrank ℝ V :=
    hd.trans (LinearEquiv.ofBijective L.toLinearMap hL).finrank_eq
  have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ h => Subtype.ext (hL.1 h)
  let b := stdOrthonormalBasis ℝ P
  obtain ⟨c⟩ := (T.normDet_ne_zero_tfae.out 2 4).mp hk
  obtain ⟨a, ha, han⟩ := append_normal_basis b hn
    (fun x => Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)
    (by simpa only [Fintype.card_fin] using hd)
  have hQ (w : T.range) : inner ℝ m (w : V) = 0 := by
    obtain ⟨x, hx⟩ := w.property
    rw [← hx]
    exact hortho x (Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)
  obtain ⟨d, hc, hdm⟩ := append_normal_basis c hm hQ
    (by simpa only [Fintype.card_fin] using hd')
  let A := T.rangeRestrict.toMatrix b.toBasis c.toBasis
  let C : Matrix (Fin (finrank ℝ P)) Unit ℝ := Matrix.of fun i _ =>
    inner ℝ (c i : V) (L n)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => inner ℝ m (L n)
  have hM : L.toLinearMap.toMatrix a.toBasis d.toBasis = Matrix.fromBlocks A C 0 D := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [A, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis, ha, hc]
      rfl
    · simp only [C, Matrix.fromBlocks_apply₁₂, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis, han, hc, Matrix.of_apply]
      rfl
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis, ha, hdm]
      exact hortho (b j) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property)
    · simp only [D, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.coe_toBasis, han, hdm, Matrix.of_apply]
      rfl
  change L.toLinearMap.normDet = T.normDet * _
  rw [L.toLinearMap.normDet_eq_norm_det_toMatrix a d,
    T.normDet_eq_norm_det_toMatrix_rangeRestrict b c, hM,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique D, norm_mul]
  rfl

/-- For a unit normal the planar Jacobian is the ambient Jacobian times the
length of the corresponding unnormalized normal. -/
theorem chart_plane_area {L B : E3 →L[ℝ] V} {n : E3} (hL : Function.Bijective L)
    (hB : ∀ z v, inner ℝ (B z) (L v) = inner ℝ z v) (hn : ‖n‖ = 1) :
    let P := (ℝ ∙ n)ᗮ
    (L.toLinearMap.domRestrict P).normDet = L.toLinearMap.normDet * ‖B n‖ := by
  have h : inner ℝ (B n) (L n) = 1 := by
    rw [hB, real_inner_self_eq_norm_sq, hn, one_pow]
  have hn' : B n ≠ 0 := by
    intro he
    rw [he, inner_zero_left] at h
    exact zero_ne_one h
  let m := ‖B n‖⁻¹ • B n
  have hm : ‖m‖ = 1 := by
    unfold m
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn')]
  have hmn : inner ℝ m (L n) = ‖B n‖⁻¹ := by
    unfold m
    rw [real_inner_smul_left, h, mul_one]
  have hmv (v : E3) (hv : inner ℝ n v = 0) : inner ℝ m (L v) = 0 := by
    unfold m
    rw [real_inner_smul_left, hB, hv, mul_zero]
  dsimp only
  rw [plane_normDet_factor hL hn hm hmv, hmn, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn'), mul_one]

open scoped Bundle ContDiff Manifold
open Bundle

local notation "I₃" => 𝓘(ℝ, E3)

/-- The Jacobian of the inverse chart on the plane normal to `n`. -/
theorem chartLift_plane_area {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    {e : OpenPartialHomeomorph N E3} (he : ContMDiffOn I₃ I₃ ∞ e e.source)
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) {y n : E3} (hy : y ∈ e.target)
    (hn : ‖n‖ = 1) :
    ((chartLift e y).toLinearMap.domRestrict (ℝ ∙ n)ᗮ).normDet =
      chartWeight e y * ‖chartNormal e y n‖ :=
  chart_plane_area (chartLift_bijective he hs hy) (inner_chartNormal_chartLift he hs hy) hn

end RemovableSingularityLean.LocalGeometry
