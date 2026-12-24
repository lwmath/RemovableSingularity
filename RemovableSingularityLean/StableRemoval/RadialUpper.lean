/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialExpansion
public import RemovableSingularityLean.StableRemoval.RadialWeighted
public import RemovableSingularityLean.StableRemoval.RadialSubstitution
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy of the corrected radial field

§7. Ellipticity and the projected expansion control the
weighted norm of X by the mass and curvature energy. The logarithmic
derivative defect bounds the energy of the test.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ


private theorem radial_upper_scalar {L D p x y a r k h f : ℝ} (hL : 0 < L)
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hy : y ≤ x) (ha : 0 ≤ a) (ha' : a ≤ L⁻¹)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hk : 0 ≤ k) (hh : |h| ≤ 1) (hl : L*x^2 ≤ p)
    (hu : |p - a*y| ≤ L⁻¹ * (D*(h^2+r*k+r)) * x) :
    f^2*p ≤ 2*(L⁻¹*(1+2*D))^2/L * (f^2 + f^2*r^2*k^2) := by
  let B := L⁻¹*(1+2*D)
  have hc : h^2+r*k+r ≤ 2*(1+r*k) := by
    have hh' : h^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hh
    linarith only [hh',hr',mul_nonneg hr hk]
  have h₁ : a*y ≤ L⁻¹ * (1+r*k) * x :=
    (mul_le_mul_of_nonneg_left hy ha).trans (mul_le_mul_of_nonneg_right
      (ha'.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
        (mul_nonneg hr hk)))) hx)
  have h₂ : p ≤ B * (1+r*k) * x := by
    have h := (le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hD) (inv_nonneg.mpr hL.le)) hx))
    unfold B
    linarith only [h,h₁]
  have h₃ : p ≤ (2*B^2/L)*(1+r^2*k^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hl hL.le,mul_le_mul_of_nonneg_left h₂ hL.le,
      sq_nonneg (L*x - B*(1+r*k)),mul_le_mul_of_nonneg_left (sq_nonneg (1-r*k)) (sq_nonneg B)]
  exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg f)).trans_eq (by unfold B; ring)

theorem radial_X_upper {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : E3 → ℝ}, (∀ x ∈ S, f x ≠ 0 → ‖x‖ < 1/8) →
      IntegrableOn (fun x => f x^2) S μ → (∫ x in S, f x^2 ∂μ) = 1 →
      let H := fun x => f x^2 * ‖x‖^2 * gapBaseCurvature S x^2
      IntegrableOn H S μ →
      ∀ hX : MemLp (radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y))
        f (radialX F S N e)) 2 ((μ).restrict S),
      ‖hX.toLp _‖^2 ≤ B * (1 + ∫ x in S, H x ∂μ) := by
  obtain ⟨D,hD,hbound⟩ := radial_expansion hL hf hell
  let B := 2*(L⁻¹*(1+2*D))^2/L
  have hD' : 0 < D := one_pos.trans_le hD
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro f hr hiM hm H hiH hX
  have hz : (0:E3) ∉ S := fun h => (hp.1 h).2 rfl
  have hb := hbound hs hz hc hn he hγ
  let X := radialX F S N e
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hX.toLp _) (hX.toLp _)
  have hu := integral_mono_ae hi ((hiM.add hiH).const_mul B) (by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),hX.coeFn_toLp] with x hx hx'
    have hnx := (hn x hx).1
    have hux := (hp.1 hx).1
    have hg := hf _ hux _ (norm_ne_zero_iff.mp (hnx.trans_ne one_ne_zero))
    have hll := (hell _ hux _ hnx).2.2
    have hv := radial_X_tangent F e hs hc hn hx
    obtain ⟨ho,hu'⟩ := flux_oriented_frame hnx (he x hx).1 (he x hx).2
    have hid := radial_weighted_point (F := F) (n := N)
      (e := fun y => fluxOrientedFrame (N y) (e y)) («U» := X) (V := X)
      (x := x) hL hg hll hnx ho hu' hv hv f
    change ⟪hX.toLp _ x,hX.toLp _ x⟫ ≤ B * (f x^2 + H x)
    rw [hx',hid]
    by_cases hfx : f x = 0
    · simp [H,hfx]
    have hproj := (radial_projected_point hL hL' hf hell (hp.1 hx) hnx (he x hx).1
      (he x hx).2 (hγ x hx) (hb x hx (hr x hx hfx))).2 _ hv
    have ha := radial_A_bounds hL hf hell hux hnx (he x hx).1 (he x hx).2
    have hx₀ : x ≠ 0 := (hp.1 hx).2
    have hR : ‖‖x‖⁻¹ • svProj (N x) x‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (tube_proj_le hnx x)
        (inv_nonneg.mpr (norm_nonneg _))).trans_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀))
    exact radial_upper_scalar (f := f x) hL hD'.le (norm_nonneg _)
      ((real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hR))
      (hL.le.trans ha.1) ha.2 (norm_nonneg x) (mem_ball_zero_iff.mp hux).le
      (gapBaseCurvature_nonneg S x) (radial_speed_sq (n := N) hx₀ hnx).1 (hll _ hv) hproj)
  rw [← MeasureTheory.L2.inner_def,real_inner_self_eq_norm_sq,integral_const_mul,
    integral_add' hiM hiH,hm] at hu
  exact hu

private theorem radial_defect_control {L f p : ℝ} {V : E3} (hL : 0 < L)
    (hp : L*‖V‖^2 ≤ p) (G : E3) :
    L*‖G‖^2 ≤ f^2*p + L*‖f • V - (2:ℝ) • G‖^2 := by
  let D := f • V - (2:ℝ) • G
  have ht : 2*‖G‖ ≤ ‖D‖ + ‖f • V‖ := by
    have h := norm_le_norm_sub_add ((2:ℝ) • G) (f • V)
    rwa [norm_sub_rev,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have hg : ‖G‖^2 ≤ ‖f • V‖^2 + ‖D‖^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) ht 2,
      sq_nonneg (‖D‖ - ‖f • V‖),sq_nonneg ‖G‖]
  refine (mul_le_mul_of_nonneg_left hg hL.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

theorem radial_gradient_bound {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e Γ : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hΓ : ∀ x ∈ S, ⟪N x,Γ x⟫ = 0)
    (hiG : IntegrableOn (fun x => ‖x‖^2 * ‖gapBaseGradient S f x‖^2) S μ)
    (hiδ : IntegrableOn (radialDefect S f Γ) S μ)
    (hY : MemLp (radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y))
      f Γ) 2 ((μ).restrict S)) :
    L * (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 ∂μ) ≤
      ‖hY.toLp _‖^2 + L * (∫ x in S, radialDefect S f Γ x ∂μ) := by
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hY.toLp _) (hY.toLp _)
  have hu := integral_mono_ae (hiG.const_mul L) (hi.add (hiδ.const_mul L)) (by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),hY.coeFn_toLp] with x hx hx'
    have hnx := (hn x hx).1
    have hux := (hp.1 hx).1
    have hg := hf _ hux _ (norm_ne_zero_iff.mp (hnx.trans_ne one_ne_zero))
    have hll := (hell _ hux _ hnx).2.2
    obtain ⟨ho,hu'⟩ := flux_oriented_frame hnx (he x hx).1 (he x hx).2
    have hid := radial_weighted_point (F := F) (n := N)
      (e := fun y => fluxOrientedFrame (N y) (e y)) («U» := Γ) (V := Γ)
      (x := x) hL hg hll hnx ho hu' (hΓ x hx) (hΓ x hx) f
    change L * (‖x‖^2 * ‖gapBaseGradient S f x‖^2) ≤
      ⟪hY.toLp _ x,hY.toLp _ x⟫ + L * radialDefect S f Γ x
    rw [hx',hid]
    have h := radial_defect_control (V := Γ x) (f := f x) hL (hll _ (hΓ x hx))
      (‖x‖ • gapBaseGradient S f x)
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow] at h
    exact h)
  rw [integral_const_mul,integral_add' hi (hiδ.const_mul _),
    ← MeasureTheory.L2.inner_def,real_inner_self_eq_norm_sq,integral_const_mul] at hu
  exact hu

end RemovableSingularityLean.StableRemoval
