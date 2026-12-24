/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.ProjectedField
public import RemovableSingularityLean.FiniteGenus.Collar
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-!
# Index of an interior zero on a height cut

§3. Compute the differential of the vector field in the coordinates
given by the graph inverse. At a zero the differentiated projection is
tangent, so the coordinate differential and the fixed-leaf Hessian differ
by a scalar and the Gram matrix. This works in an arbitrary basis.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ
variable {S : Set E3} {p x n : E3} {R ε : ℝ} {φ : Plane → E3}
  {Q : E3 →L[ℝ] Plane} {u : E3 → ℝ} {ℓ : ℝ → E3 → ℝ}

private theorem gram_factor (A : Plane →L[ℝ] Plane) (b : Module.Basis (Fin 2) ℝ Plane) :
    (Matrix.of fun i j => ⟪A (b i), b j⟫).det = A.det * (Matrix.gram ℝ b).det := by
  let M := LinearMap.toMatrix b b A.toLinearMap
  have he : (Matrix.of fun i j => ⟪A (b i), b j⟫) = M.transpose * Matrix.gram ℝ b := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    have h := congrArg (fun w => ⟪w, b j⟫) (b.sum_repr (A (b i)))
    simp only [sum_inner, real_inner_smul_left] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, show M k i = _ from LinearMap.toMatrix_apply _ _ _ _ _]
    rfl
  rw [he, Matrix.det_mul, Matrix.det_transpose]
  unfold M
  rw [LinearMap.det_toMatrix]

private theorem coords_det_neg (A : Plane →L[ℝ] Plane) (b : Module.Basis (Fin 2) ℝ Plane)
    (H : Mat₂) (hH : H.det < 0) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ i j, ⟪A (b i), b j⟫ = c * H i j) :
    A.det < 0 := by
  have hm : (Matrix.of fun i j => ⟪A (b i), b j⟫) = c • H := by
    ext i j
    exact he i j
  have h := gram_factor A b
  rw [hm, Matrix.det_smul, Fintype.card_fin] at h
  have hneg : A.det * (Matrix.gram ℝ b).det < 0 := by
    rw [← h]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hH
  exact neg_of_mul_neg_left hneg (Matrix.posSemidef_gram ℝ b).det_nonneg

private theorem normal_chart.local_projection (h : normal_chart S x n φ) (hs : embedded_surface S) :
    ∃ ν : Plane → E3, ContDiffAt ℝ 1 ν 0 ∧
      (∀ᶠ a in 𝓝 0, ‖ν a‖ = 1) ∧
      (∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0) ∧
      ∀ᶠ a in 𝓝 0, ∀ v, surfaceProjection hs (φ a) v = v - ⟪v, ν a⟫ • ν a := by
  have hx : x ∈ S := h.2.1 ▸ h.2.2.2.1.self_of_nhds
  obtain ⟨ν, hc, he⟩ := local_projection_normal hs hx
  have hφ := h.2.2.1
  have h0 := h.2.1
  have ht := hφ.continuousAt.tendsto
  rw [h0] at ht
  have ha := ((ht.eventually he).and h.2.2.2.1).mono fun _ hy => hy.1 hy.2
  refine ⟨ν ∘ φ, (show ContDiffAt ℝ 1 ν (φ 0) by rwa [h0]).comp 0
    (hφ.of_le (by norm_num)), ha.mono fun _ hy => hy.1, ?_, ha.mono fun _ hy => hy.2.1⟩
  filter_upwards [ha, h.2.2.2.1.eventually_nhds, hφ.eventually (by norm_num)] with a hy hm hd v
  obtain ⟨g, hg, hg'⟩ := hy.2.2
  apply hg'
  have hz : g ∘ φ =ᶠ[𝓝 a] fun _ => 0 :=
    (hm.and (hd.continuousAt.eventually hg.2.2)).mono fun _ hz => hz.2.mp hz.1
  have hh := hz.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (strict_surface_equation hg).1.hasFDerivAt.differentiableAt
    (hd.differentiableAt (by norm_num)), fderiv_const_apply] at hh
  exact DFunLike.congr_fun hh v

private theorem tangent_differential {ν X : Plane → E3}
    (hc : DifferentiableAt ℝ ν 0) (hd : DifferentiableAt ℝ X 0) (hz : X 0 = 0)
    (ht : ∀ᶠ a in 𝓝 0, ⟪ν a, X a⟫ = 0) (v : Plane) :
    ⟪ν 0, fderiv ℝ X 0 v⟫ = 0 := by
  have he := DFunLike.congr_fun ((hc.hasFDerivAt.inner ℝ hd.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq ht)) v
  change ⟪ν 0, fderiv ℝ X 0 v⟫ + ⟪fderiv ℝ ν 0 v, X 0⟫ = 0 at he
  rwa [hz, inner_zero_right, add_zero] at he

private theorem normal_chart.coords_pair (h : normal_chart S x n φ)
    (hQ : ∀ᶠ y in 𝓝 0, Q (φ y - x) = y)
    {ν : Plane → E3} (hν : ‖ν 0‖ = 1) (ht : ∀ v, ⟪ν 0, fderiv ℝ φ 0 v⟫ = 0)
    (w : E3) (hw : ⟪ν 0, w⟫ = 0) (v : Plane) :
    ⟪Q w, v⟫ = ⟪w, fderiv ℝ φ 0 v⟫ := by
  have hw' : ⟪n, w⟫ = 0 := by
    rcases h.unit_normal_sign hν ht with he | he
    · rwa [he] at hw
    · rwa [he, inner_neg_left, neg_eq_zero] at hw
  obtain ⟨i, hi, he⟩ := h.2.2.2.2.2.1
  obtain ⟨a, rfl⟩ := (he _).mp hw'
  have hD := Q.hasFDerivAt.comp 0
    ((h.2.2.1.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)
  have heq : Q (fderiv ℝ φ 0 a) = a :=
    DFunLike.congr_fun (hD.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hQ)) a
  rw [hi] at heq
  rw [heq, hi, i.inner_map_map]

/-- Compute the coordinate determinant in the graph projection Q. The
direction and all differentiability assumptions concern a single leaf
and the first derivatives of the family at the contact. -/
theorem normal_chart.cutField_det_neg (h : normal_chart S x n φ)
    (hs : embedded_surface S) (hx : x ∈ surface_critical S p R u)
    (hQ : ∀ᶠ y in 𝓝 0, Q (φ y - x) = y) (hε : ε ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hN : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hℓ : ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hg : DifferentiableAt ℝ (fun z : E3 × ℝ => gradient (ℓ z.2) z.1) (x, u x))
    (hne : gradient (ℓ (u x)) x ≠ 0)
    (hm : ∀ᶠ y in 𝓝 x, NormedSpace.normalize (gradient u y) =
      NormedSpace.normalize (gradient (ℓ (u y)) y))
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hdet : (Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (b i) (b j)).det < 0) :
    let Y := Q ∘ cutField hs u ε ∘ φ
    Y 0 = 0 ∧ ContDiffAt ℝ 1 Y 0 ∧ (fderiv ℝ Y 0).det < 0 := by
  intro Y
  obtain ⟨ν, hν, hunit, ht, he⟩ := h.local_projection hs
  have h0 := h.2.1
  have hc := h.2.2.1
  have hd := hc.differentiableAt (by norm_num)
  have hT := hc.continuousAt.tendsto
  rw [h0] at hT
  let m := (NormedSpace.normalize ∘ gradient u) ∘ φ
  let X := fun y => m y - ⟪m y, ν y⟫ • ν y
  have hmc : ContDiffAt ℝ 1 m 0 :=
    (show ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) (φ 0) by rwa [h0]).comp 0
      (hc.of_le (by norm_num))
  have hX : ContDiffAt ℝ 1 X 0 := hmc.sub ((hmc.inner ℝ hν).smul hν)
  have hY : Y =ᶠ[𝓝 0] fun y => (-ε) • Q (X y) := by
    filter_upwards [he] with y hy
    simp only [Y, Function.comp_apply, cutField, hy, map_smul, X, m]
  have hzero := (cutField_zero_iff (u := u) hs hx.1 hε).mpr hx
  have hX0 : X 0 = 0 := by
    have hh : (-ε) • X 0 = 0 := by
      rw [← h0] at hzero
      rw [cutField, he.self_of_nhds] at hzero
      exact hzero
    exact (smul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hε)
  have hQX := Q.contDiff.contDiffAt.comp 0 hX
  refine ⟨by simp only [Y, Function.comp_apply, h0, hzero, map_zero],
    (hQX.const_smul (-ε)).congr_of_eventuallyEq hY, ?_⟩
  have hdX := hX.differentiableAt one_ne_zero
  have hdY := (Q.hasFDerivAt.comp 0 hdX.hasFDerivAt).const_smul (-ε)
  have hty : ∀ᶠ y in 𝓝 0, ⟪ν y, X y⟫ = 0 := by
    filter_upwards [hunit] with y hy
    unfold X
    rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hy, one_pow, mul_one, real_inner_comm, sub_self]
  have hu' : HasFDerivAt (u ∘ φ) (0 : Plane →L[ℝ] ℝ) 0 := by
    have huφ : DifferentiableAt ℝ u (φ 0) := by rwa [h0]
    have ha := (huφ.comp 0 hd).hasFDerivAt
    rw [(h.critical_iff hs hx.1 hu).mp hx] at ha
    exact ha
  have hg' : DifferentiableAt ℝ (fun z : Plane × ℝ => gradient (ℓ z.2) (φ z.1))
      (0, (u ∘ φ) 0) := by
    have hg₀ : DifferentiableAt ℝ (fun z : E3 × ℝ => gradient (ℓ z.2) z.1)
        (φ 0, (u ∘ φ) 0) := by simpa only [Function.comp_apply, h0] using hg
    exact hg₀.comp (0, (u ∘ φ) 0) (f := fun z : Plane × ℝ => (φ z.1, z.2))
      ((hd.comp (0, (u ∘ φ) 0) (f := Prod.fst) differentiableAt_fst).prodMk differentiableAt_snd)
  have hℓ' : ContDiffAt ℝ 2 (ℓ ((u ∘ φ) 0)) (φ 0) := by
    simpa only [Function.comp_apply, h0] using hℓ
  have hn : gradient (ℓ ((u ∘ φ) 0)) (φ 0) ≠ 0 := by
    simpa only [Function.comp_apply, h0] using hne
  have hnorm := norm_ne_zero_iff.mpr hne
  refine coords_det_neg _ b _ hdet (c := -ε / ‖gradient (ℓ (u x)) x‖)
    (div_ne_zero (neg_ne_zero.mpr hε) hnorm) ?_
  intro i j
  have hh := projected_field_hessian (m := m) hc hℓ' hu' hg' hn (hT.eventually hm)
    ht hdX hX0 (b i) (b j)
  simp only [Function.comp_apply, h0] at hh
  have hv := tangent_differential (hν.differentiableAt one_ne_zero) hdX hX0 hty (b i)
  rw [(hdY.congr_of_eventuallyEq hY).fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, real_inner_smul_left,
    h.coords_pair hQ hunit.self_of_nhds ht.self_of_nhds _ hv,
    Matrix.of_apply, hh, ← mul_assoc, div_mul_cancel₀ _ hnorm]

end RemovableSingularityLean.FiniteGenus
