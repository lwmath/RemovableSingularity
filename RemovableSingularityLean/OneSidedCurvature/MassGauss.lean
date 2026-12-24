/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentInverse
import RemovableSingularityLean.LocalGeometry.JOProjection
import RemovableSingularityLean.FiniteGenus.MovingNormal
import Mathlib.LinearAlgebra.Determinant

/-!
# Gauss curvature independent of the graph chart

§2 and §4. Extend the shape endomorphism by the
identity on the normal line. Its determinant is the determinant of
the tangential derivative of either choice of local unit normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

/-- The selected normal is held fixed as a field when differentiating.
The added rank-one map is the identity on the normal line. -/
@[expose] noncomputable def massGauss (S : Set E3) (x : E3) : ℝ :=
  let n := gapBaseNormal S x x
  (gapTangentialShape S (gapBaseNormal S x) x + (innerSL ℝ n).smulRight n).det

private theorem mass_det_normal {n : E3} {P : Plane →L[ℝ] E3}
    {A : E3 →L[ℝ] E3} {B : Plane →L[ℝ] Plane}
    (hn : ‖n‖ = 1) (hi : Function.Injective P) (ht : ∀ v, ⟪n, P v⟫ = 0)
    (hz : A n = 0) (hA : ∀ v, A (P v) = P (B v)) :
    (A + (innerSL ℝ n).smulRight n).det = B.det := by
  let L : Plane × ℝ →ₗ[ℝ] E3 := P.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ E3 n)
  have hl (v : Plane) (r : ℝ) : L (v, r) = P v + r • n := rfl
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨v,hv⟩ := (jo_patch_range hn hi ht (w - ⟪n, w⟫ • n)).mp (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn, one_pow, mul_one, sub_self])
    exact ⟨(v, ⟪n,w⟫), by rw [hl, hv, sub_add_cancel]⟩
  have hd : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ E3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  let e := LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
  let T := LinearMap.prodMap B.toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have he : (A + (innerSL ℝ n).smulRight n).toLinearMap =
      e.toLinearMap.comp (T.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro w
    obtain ⟨⟨v,r⟩,rfl⟩ := e.surjective w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change A (L (v,r)) + ⟪n,L (v,r)⟫ • n = L (B v,r)
    rw [hl, hl, map_add, map_smul, hz, smul_zero, add_zero, hA, inner_add_right, ht,
      zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  change LinearMap.det _ = LinearMap.det B.toLinearMap
  rw [he, LinearMap.det_conj]
  unfold T
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]

variable {S : Set E3} {X : Plane → E3} {p : Plane} {n : E3}

private theorem mass_shape_sign (hs : embedded_surface S) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hn : ‖n‖ = 1) (ht : ∀ v, ⟪n, D X p v⟫ = 0) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ gapBaseNormal S (X p) (X p) = c • n := by
  obtain ⟨φ,hφ⟩ := jo_patch_chart hs hx hc hi hn ht
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hx.self_of_nhds
  have hperp (v : Plane) : ⟪gapBaseNormal S (X p) (X p), D φ 0 v⟫ = 0 := by
    rw [he]
    exact ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 _).mp
      ((hφ.tangent hf _).mpr ⟨v,rfl⟩)
  rcases hφ.unit_normal_sign (norm_gapBaseNormal hs hx.self_of_nhds) hperp with h | h
  · exact ⟨1,one_pow _,by rw [h,one_smul]⟩
  · exact ⟨-1,by norm_num,by rw [h,neg_one_smul]⟩

/-- A parametrization may use either sign of the normal and any regular
coordinates. The endomorphism is characterized by the second fundamental
form in its induced metric. -/
theorem massGauss_eq_det (hs : embedded_surface S) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hn : ‖n‖ = 1) (ht : ∀ v, ⟪n, D X p v⟫ = 0)
    {B : Plane →L[ℝ] Plane}
    (hB : ∀ v w, ⟪D X p (B v), D X p w⟫ = -⟪n, D (D X) p v w⟫) :
    massGauss S (X p) = B.det := by
  obtain ⟨c, hc₂, hsign⟩ := mass_shape_sign hs hx hc hi hn ht
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hx.self_of_nhds
  rw [he] at hsign
  let N := gapLocalNormal f ∘ X
  let A := gapTangentialShape S (gapLocalNormal f) (X p)
  have hD : HasFDerivAt N (A.comp (D X p)) p :=
    (hasFDerivWithinAt_gapLocalNormal_shape hx.self_of_nhds hf).comp_hasFDerivAt p
      (hc.differentiableAt (by decide)).hasFDerivAt hx
  have hu : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1 :=
    (hc.continuousAt.eventually (gap_local_normal_eventually hf)).mono fun _ hy => hy.2.1
  have ho : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0 := by
    filter_upwards [hc.eventually (by simp), hc.continuousAt.eventually
      (gap_local_normal_eventually hf), hx.eventually_nhds] with y hy hy' hm
    exact tangent_normal_deriv_zero hy'.2.2.1 (hy.differentiableAt (by decide)) hm
  have hA (v : Plane) : A (D X p v) = D X p ((c • B) v) := by
    have hh := jo_normal_tangent hD.differentiableAt hu v
    obtain ⟨u,hu'⟩ := (jo_patch_range hu.self_of_nhds hi ho.self_of_nhds _).mp hh
    have hid (w : Plane) : ⟪D X p u - D X p ((c • B) v), D X p w⟫ = 0 := by
      rw [inner_sub_left, hu', jo_shape_entry hc hD.differentiableAt ho,
        smul_apply, map_smul, real_inner_smul_left, hB]
      change -⟪gapLocalNormal f (X p), _⟫ - _ = _
      rw [hsign, real_inner_smul_left, mul_neg, sub_self]
    have h := hid (u - (c • B) v)
    rw [map_sub, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
      hu', hD.fderiv, ContinuousLinearMap.comp_apply] at h
    exact h
  have hz : A (N p) = 0 := by
    have h := gapTangentialShape_normal (S := S) (d := gapLocalNormal f)
      (y := X p) (by simp only [NormedSpace.normalize, (gap_local_normal_eventually hf).self_of_nhds.2.1,
        inv_one, one_smul])
    simp only [NormedSpace.normalize, (gap_local_normal_eventually hf).self_of_nhds.2.1,
      inv_one, one_smul] at h
    exact h
  rw [massGauss, he]
  refine (mass_det_normal hu.self_of_nhds hi ho.self_of_nhds hz hA).trans ?_
  change LinearMap.det (c • B.toLinearMap) = LinearMap.det B.toLinearMap
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, hc₂, one_mul]

end RemovableSingularityLean.OneSidedCurvature
