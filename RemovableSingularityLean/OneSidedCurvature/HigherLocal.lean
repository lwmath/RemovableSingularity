/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSurface
import RemovableSingularityLean.FiniteGenus.DirectionLocalFrame
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local realization of the surface scalar

§4. A chosen C¹ local normal and an orthonormal frame can
be used throughout one neighborhood. The pointwise formula then proves
continuity of V without any continuity of the choices made in its
definition.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1

variable {S : Set E3} {x n : E3} {e : Fin 2 → E3} {φ : Plane → E3}
variable {f : E3 → ℝ} {F : E3 → E3 → ℝ}

/-- The shape matrix computed by differentiating an ambient local normal. -/
@[expose] noncomputable def higherAmbientShape (N : E3 → E3) (x : E3) (e : Fin 2 → E3) : Mat :=
  Matrix.of fun i j => ⟪D N x (e i),e j⟫

/-- Every orthonormal tangent frame arises from an orthonormal basis of the
parameter plane of any centered normal chart. -/
theorem higher_tangent_basis (h : normal_chart S x n φ)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) :
    ∃ b : Frame, D φ 0 ∘ b = e := by
  obtain ⟨i,hi,hplane⟩ := h.2.2.2.2.2.1
  choose v hv using fun j => (hplane _).mp (ht j)
  have ho : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun j k => ?_
    rw [← i.inner_map_map, hv, hv, orthonormal_iff_ite.mp he]
  let b := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hb : (⇑b : Fin 2 → Plane) = v := OrthonormalBasis.coe_mk _ _
  refine ⟨b,?_⟩
  rw [hb]
  exact funext fun j => (hi _).trans (hv j)

/-- Recenter at an arbitrary point with the prescribed normal and frame.
All normal chart formulas consequently apply to these ambient entries. -/
theorem higher_ambient_frame (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪gapLocalNormal f x,e i⟫ = 0) :
    let N := gapLocalNormal f
    ∃ (φ : Plane → E3) (b : Frame), let ν := N ∘ φ
      normal_chart S x (N x) φ ∧ D φ 0 ∘ b = e ∧ ν 0 = N x ∧ ContDiffAt ℝ 1 ν 0 ∧
      (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧ (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y,D φ y v⟫ = 0) ∧
      normalMatrix φ ν b = higherAmbientShape N x e := by
  intro N
  obtain ⟨hc,hn,_,hp⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨φ,h⟩ := normal_chart_of_equation hx hf hn hp
  obtain ⟨b,hb⟩ := higher_tangent_basis h he ht
  have hc' : ContDiffAt ℝ 1 N (φ 0) := h.2.1.symm ▸ hc
  have hd := h.2.2.1
  have hN := hd.continuousAt.eventually (gap_local_normal_eventually
    (show defines_surface_at 2 f S (φ 0) from h.2.1.symm ▸ hf))
  refine ⟨φ,b,h,hb,congrArg N h.2.1,hc'.comp 0 (hd.of_le (by decide)),
    hN.mono (fun _ hy => hy.2.1), ?_, ?_⟩
  · filter_upwards [hN,hd.eventually (by simp),h.2.2.2.1.eventually_nhds] with y hy hy' hm
    exact tangent_normal_deriv_zero hy.2.2.1 (hy'.differentiableAt (by decide)) hm
  · have hb' (i) : D φ 0 (b i) = e i := congrFun hb i
    ext i j
    rw [normalMatrix, Matrix.of_apply, fderiv_comp _ (hc'.differentiableAt one_ne_zero)
      (hd.differentiableAt (by decide)), ContinuousLinearMap.comp_apply, hb', hb', h.2.1]
    rfl

/-- Smoothly extend a tangent frame to varying normal complements. -/
theorem higher_local_frame (hf : defines_surface_at 2 f S x) :
    let N := gapLocalNormal f
    ∃ E : E3 → Fin 2 → E3, ContDiffAt ℝ 1 E x ∧
      ∀ᶠ y in 𝓝 x, defines_surface_at 2 f S y ∧
        Orthonormal ℝ (E y) ∧ ∀ i, ⟪N y,E y i⟫ = 0 := by
  intro N
  have hnear := gap_local_normal_eventually hf
  have hc := hnear.self_of_nhds.1
  obtain ⟨i,hi,hm⟩ := direction_local_frame hnear.self_of_nhds.2.1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let E (y : E3) (j : Fin 2) := i (N y) (b j)
  refine ⟨E, contDiffAt_pi.mpr fun _ => (hi.comp x hc).clm_apply contDiffAt_const, ?_⟩
  filter_upwards [hnear,hc.continuousAt.eventually hm] with y hy hy'
  obtain ⟨j,hj,hplane⟩ := hy'
  have he : E y = j ∘ b := by
    unfold E N
    rw [hj]
    rfl
  rw [NormedSpace.normalize_eq_self_of_norm_eq_one hy.2.1] at hplane
  rw [he]
  exact ⟨hy.2.2.1, b.orthonormal.comp_linearIsometry j, fun k => (hplane _).mpr ⟨b k,rfl⟩⟩

private theorem higher_continuous_det {A : E3 → Mat}
    (h : ∀ i j, ContinuousAt (fun y => A y i j) x) :
    ContinuousAt (fun y => (A y).det) x := by
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- The surface Gauss curvature is continuous on every embedded C² surface. -/
theorem continuousOn_massGauss (hs : embedded_surface S) : ContinuousOn (massGauss S) S := by
  intro x hx
  obtain ⟨f,hf⟩ := hs x hx
  let N := gapLocalNormal f
  obtain ⟨E,hE,hm⟩ := higher_local_frame hf
  have hc := (gap_local_normal_eventually hf).self_of_nhds.1
  have he (i) := (contDiffAt_pi.mp hE i).continuousAt
  have hA : ContinuousAt (fun y => (higherAmbientShape N y (E y)).det) x :=
    higher_continuous_det fun i j =>
      ((hc.continuousAt_fderiv one_ne_zero).clm_apply (he i)).inner (he j)
  refine hA.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with y hy hy'
  obtain ⟨φ,b,h,_,_,hd,hu,ht,hb⟩ := higher_ambient_frame hy hy'.1 hy'.2.1 hy'.2.2
  rw [massGauss_eq_normalMatrix hs h hu.self_of_nhds (hd.differentiableAt one_ne_zero) ht b, hb]

/-- In particular V is measurable on every measurable surface region.
This continuity statement does not need stationarity. -/
theorem continuousOn_higherSurfaceV (hs : embedded_surface S)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) :
    ContinuousOn (higherSurfaceV F S) (S ∩ U) := by
  intro x hx
  obtain ⟨f,hf'⟩ := hs x hx.1
  let N := gapLocalNormal f
  obtain ⟨E,hE,hm⟩ := higher_local_frame hf'
  obtain ⟨hc,hn,_⟩ := (gap_local_normal_eventually hf').self_of_nhds
  have he (i) := (contDiffAt_pi.mp hE i).continuousAt
  have hg := hf x hx.2 (N x) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hC : ContinuousAt (fun y => (joP F (y,N y),joH F (y,N y))) x :=
    (white_coefficients_smooth hg).continuousAt.comp (f := fun z => (z,N z))
      (continuousAt_id.prodMk hc.continuousAt)
  have hD : ContinuousAt (fun y => (frameHessian (F y) (N y) (E y)).det) x :=
    higher_continuous_det fun i j => (hC.fst.clm_apply (he i)).clm_apply (he j)
  have hV : ContinuousWithinAt (fun y => Real.sqrt (1 + mixedNormalTrace F y (N y) ^ 2 / 4 -
      (frameHessian (F y) (N y) (E y)).det * massGauss S y)) (S ∩ U) x :=
    (continuousWithinAt_const.add ((hC.snd.pow 2).continuousWithinAt.div_const 4) |>.sub
      (hD.continuousWithinAt.mul (((continuousOn_massGauss hs).mono inter_subset_left) x hx))).sqrt
  refine hV.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with y hy hy'
  obtain ⟨φ,_,h,_⟩ := higher_ambient_frame hy.1 hy'.1 hy'.2.1 hy'.2.2
  exact higherSurfaceV_frame hs h hy.2 hh hy'.2.1 hy'.2.2

end RemovableSingularityLean.OneSidedCurvature
