/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the two moments in the first test

§7. The partition is quadratic. In the
annulus of radius R the area element in annulus units is (r/R)² dm.
Only the active pieces require comparisons between the radii.
-/

public section

namespace RemovableSingularityLean.Weights

open Real MeasureTheory OneSidedCurvature Set
open scoped ContDiff

variable {φ : ℝ → ℝ} {a η s d t : ℝ}

/-- The logarithm of the profile is η-Lipschitz in log radius. -/
theorem band_psi_log_ratio (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hd : 0 < d) (hs : 0 < s) (hlog : |log d - log s| ≤ a) (t : ℝ) :
    bandPsi φ η t d ≤ exp (η*a) * bandPsi φ η t s := by
  let f := fun u => log (bandPsi φ η t (exp u))
  let b := fun u => -(η/2) * (1 + φ (η/32 * (u - log t)))
  have hf (u) (_ : u ∈ (univ : Set ℝ)) : HasDerivWithinAt f (b u) univ u :=
    (band_psi_deriv hc η t u).hasDerivWithinAt
  have hb (u) (_ : u ∈ (univ : Set ℝ)) : ‖b u‖ ≤ η := by
    obtain ⟨hl',hu'⟩ := (band_primitive_bounds hc hmon hl hr).1 (η/32 * (u - log t))
    rw [Real.norm_eq_abs,abs_le]
    unfold b
    constructor <;> linarith only [mul_nonneg hη.le hl', mul_le_mul_of_nonneg_left hu' hη.le,hη]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ (log s)) (mem_univ (log d))
  simp only [f,Real.norm_eq_abs,exp_log hs,exp_log hd] at h
  have h₁ : 0 < bandPsi φ η t d := exp_pos _
  have h₂ : 0 < bandPsi φ η t s := exp_pos _
  rw [← log_le_log_iff h₁ (mul_pos (exp_pos _) h₂), log_mul (exp_pos _).ne' h₂.ne',log_exp]
  exact sub_le_iff_le_add.mp ((abs_le.mp h).2.trans (mul_le_mul_of_nonneg_left hlog hη.le))

/-- The factor on the right includes both powers from the change of area. -/
theorem band_moment_radius {v : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hu : s ≤ a*v*d) :
    d ^ (-2 : ℝ) ≤ a^2 * v^2 * s ^ (-2 : ℝ) := by
  rw [rpow_neg hd.le,rpow_neg hs.le,rpow_two,rpow_two,← mul_pow,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (pow_pos hd 2) (pow_pos hs 2)).mpr (by
    rw [one_mul,← mul_pow]
    exact pow_le_pow_left₀ hs.le hu 2)

@[expose] noncomputable def bandAnnularMomentDensity (W χ s : E3 → ℝ)
    (φ : ℝ → ℝ) (η t R : ℝ) (x : E3) : ℝ :=
  χ x ^ 2 * W x * (‖x‖ / R)^2 * s x ^ (-2 : ℝ) * bandPsi φ η t (s x)

theorem band_moment_comparison {S : Set E3} {δ : ℕ → ℝ} {M : ℝ} {i : ℕ}
    {χ W : E3 → ℝ} {F : Finset ℕ} {u s : ℕ → E3 → ℝ} {R : ℕ → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hi : 0 < i)
    (hm : MeasurableSet (countCore S M δ i))
    (hw : ∀ x ∈ countCore S M δ i, 0 < W x)
    (hχ : ∀ x ∈ countCore S M δ i, χ x ^ 2 = ∑ n ∈ F, (u n x)^2)
    (hscale : ∀ x ∈ countCore S M δ i, ∀ n ∈ F, u n x ≠ 0 →
      let d := relativeCurvatureRadius S x
      0 < s n x ∧ s n x ≤ a*(‖x‖ / R n)*d ∧ |log d - log (s n x)| ≤ a)
    (hf : IntegrableOn (fun x => χ x ^ 2 * bandMomentDensity S W φ η M δ i x)
      (countCore S M δ i) radialMeasure) :
    let U := countCore S M δ i
    let t := bandCutoff (δ (i+1)*M)/1000
    let g := fun n => bandAnnularMomentDensity W (u n) (s n) φ η t (R n)
    (∀ n ∈ F, IntegrableOn (g n) U radialMeasure) →
    (∫ x in U, χ x ^ 2 * bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤
      a^2 * exp (η*a) * (∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure) := by
  intro U t g hint
  rw [← integral_finsetSum F hint, ← integral_const_mul]
  refine setIntegral_mono_on hf ((integrable_finsetSum F hint).const_mul _) hm ?_
  intro x hx
  let d := relativeCurvatureRadius S x
  have hd : 0 < d := lt_trans (exp_pos _) (hx.2.resolve_left hi.ne')
  have hw' := hw x hx
  rw [hχ x hx, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro n hn
  change u n x ^ 2 * (W x * d ^ (-2 : ℝ) * bandPsi φ η t d) ≤
    a^2 * exp (η*a) * (u n x ^ 2 * W x * (‖x‖ / R n)^2 *
      s n x ^ (-2 : ℝ) * bandPsi φ η t (s n x))
  by_cases hu : u n x = 0
  · rw [hu]
    ring_nf
    exact le_rfl
  obtain ⟨hs,hv,hlog⟩ := hscale x hx n hn hu
  have hd' := band_moment_radius hd hs hv
  have hp := band_psi_log_ratio hc hmon hl hr hη hd hs hlog t
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hd' hw'.le)
    hp (show 0 ≤ bandPsi φ η t d from (exp_pos _).le) (by positivity)) (sq_nonneg _)).trans_eq ?_
  ring

end RemovableSingularityLean.Weights
