/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrameDet
public import RemovableSingularityLean.LocalGeometry.JOAreaBase
public import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Area density in a projected orthonormal frame

§4. If the differential sends the projected frame back
to the given orthonormal vectors, its two-dimensional Jacobian times the
absolute projected determinant is one. The sign at the center persists
throughout the coordinate disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Set Metric Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)

/-- Linear area change from the coordinates of an orthonormal frame. -/
theorem higher_frame_det_abs (L : Plane →ₗ[ℝ] E3) (v : Fin 2 → Plane)
    (he : Orthonormal ℝ (fun i => L (v i))) :
    |higherFrameDet v| * L.normDet = 1 := by
  let V := (e).toBasis.constr ℝ v
  have hV (i) : V (e i) = v i := (e).toBasis.constr_basis ℝ v i
  have hdet : V.det = higherFrameDet v := by
    rw [← LinearMap.det_toMatrix (e).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, hV, EuclideanSpace.basisFun_repr, higherFrameDet]
    rw [mul_comm (v 1 0)]
  have hG : Matrix.gram ℝ (fun i => (L.comp V) (e i)) = 1 := by
    ext i j
    rw [Matrix.gram_apply, Matrix.one_apply, LinearMap.comp_apply, LinearMap.comp_apply, hV, hV]
    exact orthonormal_iff_ite.mp he i j
  have hs : (L.comp V).normDet ^ 2 = (Matrix.gram ℝ (fun i => (L.comp V) (e i))).det :=
    (L.comp V).normDet_sq_eq_det_gram e
  rw [hG, Matrix.det_one] at hs
  rw [← hdet, ← LinearMap.normDet_eq_abs_det, mul_comm, ← V.normDet_comp_of_finrank_eq L rfl]
  exact (sq_eq_one_iff.mp hs).resolve_right (by linarith [(L.comp V).normDet_nonneg])

variable {X N : Plane → E3} {Q : E3 →L[ℝ] Plane} {E : Fin 2 → Plane → E3}
    {x : E3} {R : ℝ}

/-- The fixed projection inverts the differential in these unscaled coordinates. -/
theorem higher_projection_deriv (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ B R, Q (X y - x) = y) (y) (hy : y ∈ B R) (v : Plane) :
    Q (D X y v) = v := by
  have hd := Q.hasFDerivAt.comp y
    (((hc y hy).differentiableAt (by decide)).hasFDerivAt.sub_const x)
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hy).mono fun z hz => hq z hz))) v

/-- The area density in the original coordinates is the reciprocal of
the positive determinant of the projected orthonormal frame. -/
theorem higher_chart_density (hQ₀ : ∀ i, Q (E i 0) = e i)
    (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y)
    (hn : ∀ y ∈ B R, ‖N y‖ = 1)
    (ht : ∀ y ∈ B R, ∀ v, ⟪N y, D X y v⟫ = 0)
    (hq : ∀ y ∈ B R, Q (X y - x) = y)
    (hd : ∀ y ∈ B R, ∀ i, ContDiffAt ℝ 1 (E i) y)
    (he : ∀ y ∈ B R, Orthonormal ℝ (fun i => E i y))
    (hE : ∀ y ∈ B R, ∀ i, ⟪N y, E i y⟫ = 0) :
    let J := fun y => higherFrameDet (fun i => Q (E i y))
    ∀ y ∈ B R, 0 < J y ∧ J y * joArea X y = 1 ∧ ContDiffAt ℝ 1 J y ∧
      (∀ v, Q (D X y v) = v) ∧ (∀ i, D X y (Q (E i y)) = E i y) := by
  intro J
  have hq' := higher_projection_deriv hc hq
  have hback (y) (hy : y ∈ B R) (i) : D X y (Q (E i y)) = E i y := by
    have hi : Function.Injective (D X y) := Function.LeftInverse.injective (hq' y hy)
    obtain ⟨v,hv⟩ := (jo_patch_range (hn y hy) hi (ht y hy) _).mp (hE y hy i)
    rw [← hv, hq' y hy]
  have ha (y) (hy : y ∈ B R) : |J y| * joArea X y = 1 := by
    apply higher_frame_det_abs (D X y).toLinearMap (fun i => Q (E i y))
    change Orthonormal ℝ (fun i => D X y (Q (E i y)))
    simp only [hback y hy]
    exact he y hy
  have hj (y) (hy : y ∈ B R) : ContDiffAt ℝ 1 J y := by
    have h (i j) : ContDiffAt ℝ 1 (fun z => Q (E i z) j) y :=
      (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp y
        (Q.contDiff.contDiffAt.comp y (hd y hy i))
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hcont : ContinuousOn J (B R) := fun y hy => (hj y hy).continuousAt.continuousWithinAt
  have h₀ : J 0 = 1 := by simp [J, higherFrameDet, hQ₀, EuclideanSpace.basisFun_apply]
  intro y hy
  have hpos : 0 < J y := by
    by_contra! hle
    obtain ⟨z,hz,hz'⟩ := isPreconnected_ball.intermediate_value hy
      (mem_ball_self (pos_of_mem_ball hy)) hcont (show (0 : ℝ) ∈ Icc (J y) (J 0) from
        ⟨hle, h₀.symm ▸ zero_le_one⟩)
    have h := ha z hz
    rw [hz', abs_zero, zero_mul] at h
    exact zero_ne_one h
  exact ⟨hpos, by rw [← abs_of_pos hpos]; exact ha y hy, hj y hy, hq' y hy, hback y hy⟩

end RemovableSingularityLean.OneSidedCurvature
