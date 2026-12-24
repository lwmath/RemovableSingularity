/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteBoundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Angular derivatives of the boundary circle

§3. In the plane coordinates of the cylindrical cut, the angular
velocity and acceleration are planar vectors of length equal to the
radius. These estimates use the original scale of the boundary graph.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open scoped RealInnerProductSpace

/-- The polar parametrization in the plane selected by the boundary graph
has constant speed and constant acceleration norm. -/
theorem white_circle_derivatives (i : ℂ →ₗᵢ[ℝ] E3) {n : E3}
    (hi : ∀ w : E3, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) {r : ℝ} (hr : 0 < r) :
    let a := fun t : ℝ => r • i (Circle.exp t).val
    ContDiff ℝ 2 a ∧ ∀ t, ‖deriv a t‖ = r ∧ ‖deriv (deriv a) t‖ = r ∧
      ⟪deriv a t, n⟫ = 0 ∧ ⟪deriv (deriv a) t, n⟫ = 0 := by
  intro a
  let u := fun t : ℝ => (Circle.exp t).val
  let L : ℂ →L[ℝ] E3 := r • i.toContinuousLinearMap
  have hc : ContDiff ℝ 2 u :=
    (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp
  refine ⟨L.contDiff.comp hc, ?_⟩
  have hu (t : ℝ) : HasDerivAt u (u t * Complex.I) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using!
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hd {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
      deriv (fun s => L (f s)) t = L v :=
    (L.hasFDerivAt.comp_hasDerivAt t h).deriv
  have hda : deriv a = fun t => L (u t * Complex.I) := funext fun t => hd (hu t)
  have he (z : ℂ) (hz : ‖z‖ = 1) : ‖L z‖ = r ∧ ⟪L z, n⟫ = 0 := by
    change ‖r • i z‖ = r ∧ ⟪r • i z, n⟫ = 0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, i.norm_map, hz, mul_one]
    exact ⟨rfl, (hi _).mpr ⟨r • z, map_smul i r z⟩⟩
  intro t
  have hv : ‖u t * Complex.I‖ = 1 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    exact Circle.norm_coe _
  obtain ⟨hv₁, hv₂⟩ := he _ hv
  obtain ⟨ha₁, ha₂⟩ := he (u t * Complex.I * Complex.I)
    (by rw [norm_mul, hv, Complex.norm_I, mul_one])
  rw [hda, hd ((hu t).mul_const Complex.I)]
  exact ⟨hv₁, ha₁, hv₂, ha₂⟩

end RemovableSingularityLean.RemovalCriteria
