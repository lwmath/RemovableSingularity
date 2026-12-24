/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Collar
public import RemovableSingularityLean.FiniteGenus.IndexLinear
public import RemovableSingularityLean.FiniteGenus.IndexPhase
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Winding around a simple zero of the cut field

§3. Use a single real-linear coordinate system on both the
domain and the range. On all sufficiently small circles the map stays
strictly within the norm of its dominant rotating term. The relative
error therefore has a continuous single-valued argument.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set
open scoped ComplexConjugate

local notation "rot" => (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))

/-- The actual phase increment on every sufficiently small coordinate
circle. This definition refers to values of the field and has no
derivative or determinant in its statement. -/
@[expose] def winds_at_zero (F : ℂ → ℂ) (k : ℤ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
    let P := fun t : ℝ => F ((r : ℂ) * rot t)
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t, P t ≠ 0 ∧ P t = (‖P t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + (k : ℝ) * (2 * Real.pi)

private theorem index_error {F : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hF : HasFDerivAt F L 0) (h0 : F 0 = 0)
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt F z)
    {A B : ℂ} (hl : ∀ z, L z = A * z + B * star z)
    (he : L.det = ‖A‖ ^ 2 - ‖B‖ ^ 2) (hd : L.det ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      let P := fun t : ℝ => F ((r : ℂ) * rot t)
      Continuous P ∧ (∀ t, P (t + 2 * Real.pi) = P t) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ t, ‖P t - c * Complex.exp
        (((determinant_sign L.det : ℂ) * (t : ℂ)) * Complex.I)‖ < ‖c‖ := by
  let δ := |‖A‖ - ‖B‖| / 2
  have hn : ‖A‖ ≠ ‖B‖ := fun h => hd (by rw [he, h, sub_self])
  have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  have hlittle := (hasFDerivAt_iff_isLittleO.mp hF).def hδ
  obtain ⟨s, hs, hh⟩ := Metric.mem_nhds_iff.mp (hc.and hlittle)
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  intro P
  let w := fun t : ℝ => (r : ℂ) * rot t
  have hw (t) : ‖w t‖ = r := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hm (t) := hh (show w t ∈ ball (0 : ℂ) s from mem_ball_zero_iff.mpr ((hw t).trans_lt hr.2))
  have herr (t) : ‖P t - (A * w t + B * star (w t))‖ ≤ δ * r := by
    have h := (hm t).2
    simpa only [h0, sub_zero, hl, hw] using h
  have hper (t : ℝ) : rot (t + 2 * Real.pi) = rot t := by
    dsimp only
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
  have hwc : Continuous w := by unfold w; fun_prop
  refine ⟨continuous_iff_continuousAt.mpr fun t => (hm t).1.comp hwc.continuousAt,
    fun t => by simp only [P, hper], ?_⟩
  have tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  rcases lt_or_gt_of_ne hd with hd' | hd'
  · have hb := (sq_lt_sq₀ (norm_nonneg A) (norm_nonneg B)).mp (by linarith)
    have hbn := (norm_nonneg A).trans_lt hb
    refine ⟨B * r, mul_ne_zero (norm_pos_iff.mp hbn) (Complex.ofReal_ne_zero.mpr hr.1.ne'), ?_⟩
    intro t
    have hsig : determinant_sign L.det = -1 := by
      simp [determinant_sign, hd', hd'.not_gt]
    have hrot : Complex.exp (((determinant_sign L.det : ℂ) * (t : ℂ)) * Complex.I) =
        star (rot t) := by
      rw [hsig, Complex.star_def, ← Complex.exp_conj]
      simp
    rw [hrot, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    have hterm : B * r * star (rot t) = B * star (w t) := by
      rw [mul_assoc, show star (w t) = (r : ℂ) * star (rot t) by simp [w]]
    rw [hterm]
    apply lt_of_le_of_lt (tri (P t)
      (A * w t + B * star (w t)) (B * star (w t)))
    rw [add_sub_cancel_right, norm_mul, hw]
    apply lt_of_le_of_lt (add_le_add (herr t) le_rfl)
    rw [← add_mul]
    apply mul_lt_mul_of_pos_right _ hr.1
    unfold δ
    rw [abs_of_neg (sub_neg.mpr hb)]
    linarith
  · have ha := (sq_lt_sq₀ (norm_nonneg B) (norm_nonneg A)).mp (by linarith)
    have han := (norm_nonneg B).trans_lt ha
    refine ⟨A * r, mul_ne_zero (norm_pos_iff.mp han) (Complex.ofReal_ne_zero.mpr hr.1.ne'), ?_⟩
    intro t
    have hsig : determinant_sign L.det = 1 := by simp [determinant_sign, hd']
    rw [hsig, Int.cast_one, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, mul_assoc]
    apply lt_of_le_of_lt (tri (P t)
      (A * w t + B * star (w t)) (A * w t))
    rw [add_sub_cancel_left, norm_mul, norm_star, hw]
    apply lt_of_le_of_lt (add_le_add (herr t) le_rfl)
    rw [← add_mul]
    apply mul_lt_mul_of_pos_right _ hr.1
    unfold δ
    rw [abs_of_pos (sub_pos.mpr ha)]
    linarith

/-- The nonzero determinant determines the winding of the actual
field on small circles, in any common real-linear coordinates. -/
theorem index_winding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} (e : ℂ ≃L[ℝ] E) (h0 : F x = 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt F y) (hd : DifferentiableAt ℝ F x)
    (hne : (fderiv ℝ F x).det ≠ 0) :
    winds_at_zero (fun z => e.symm (F (x + e z))) (determinant_sign (fderiv ℝ F x).det) := by
  let G := fun z : ℂ => e.symm (F (x + e z))
  let L := e.symm.toContinuousLinearMap.comp ((fderiv ℝ F x).comp e.toContinuousLinearMap)
  have he : L.det = (fderiv ℝ F x).det :=
    LinearMap.det_conj (fderiv ℝ F x).toLinearMap e.symm.toLinearEquiv
  have hg : HasFDerivAt G L 0 := by
    have h₁ := (e.toContinuousLinearMap.hasFDerivAt (x := (0 : ℂ))).const_add x
    have h₂ : HasFDerivAt F (fderiv ℝ F x) (x + e 0) := by
      rw [map_zero, add_zero]
      exact hd.hasFDerivAt
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp 0 (h₂.comp 0 h₁)
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt G z := by
    have hcont : Continuous (fun z => x + e z) := continuous_const.add e.continuous
    have ht : Tendsto (fun z => x + e z) (𝓝 0) (𝓝 x) := by simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hc] with z hz
    exact e.symm.continuous.continuousAt.comp (hz.comp (f := fun z => x + e z) hcont.continuousAt)
  obtain ⟨A, B, hs, hdet⟩ := index_linear L
  rw [← he]
  filter_upwards [index_error hg (by simp [G, h0]) hh hs hdet (he.trans_ne hne)] with r hr
  obtain ⟨h, hp, c, hc', hh'⟩ := hr
  exact index_phase hc' h hp hh'

end RemovableSingularityLean.FiniteGenus
