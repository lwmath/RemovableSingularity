/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalBall
public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.IntrinsicFlux.FluxTerminalTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A nonnegative integral for the terminal trace

§5. Use the fixed terminal curvature for the real integral.
Only after passing to nonnegative integrals do we enlarge it to the
supremum on a moving intrinsic ball.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

/-- Energy with the curvature supremum of §5 in place of pointwise curvature. -/
@[expose] noncomputable def fluxStarEnergy (S : Set E3) (s f : E3 → ℝ) (a : ℝ) (x : E3) : ℝ≥0∞ :=
  E (‖gapBaseGradient S f x‖ ^ 2 + fluxCurvatureStar S s a x ^ 2 * f x ^ 2)

theorem flux_terminal_energy {S : Set E3} {s f : E3 → ℝ} {γ : ℝ → E3}
    {l T a b : ℝ} {L : ℝ≥0} {j : ℝ → ℝ}
    (hl : 0 < l) (ht : 2*l ≤ T) (hb : b ∈ Ioc 0 (1/16))
    (hs : s (γ T) = l + T) (hc : (l+T) * gapBaseCurvature S (γ T) ≤ 2)
    (hstar : ∀ t ∈ Icc (T - b*(l+T)) T,
      gapBaseCurvature S (γ T) ≤ fluxCurvatureStar S s a (γ t))
    (hj : ContinuousOn j (Icc l T)) (hn : 0 ≤ j T)
    (hw : ∀ t ∈ Icc (T - b*(l+T)) T, j T ≤ 2 * j t)
    (hf : LipschitzOnWith L (f ∘ γ) (Icc l T))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc l T), |deriv (f ∘ γ) t| ≤ ‖gapBaseGradient S f (γ t)‖) :
    E (f (γ T) ^ 2 * s (γ T) * gapBaseCurvature S (γ T) ^ 2 * j T) ≤
      E (4/b) * ∫⁻ t in Ioc l T, fluxStarEnergy S s f a (γ t) * E (j t) := by
  let c := gapBaseCurvature S (γ T)
  let r := b*(l+T)
  let g := f ∘ γ
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hb0 := hb.1
  have hp : 0 < l+T := by linarith only [hl,ht]
  have hr : 0 < r := mul_pos hb0 hp
  have he : l ≤ T-r := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right hb.2 hp.le,ht,hl]
  have hcr : r*c ≤ 1 := by
    rw [show r*c = b*((l+T)*c) by unfold r; ring]
    exact (mul_le_mul_of_nonneg_left hc hb0.le).trans (by linarith only [hb.2])
  have hi : Icc (T-r) T ⊆ Icc l T := Icc_subset_Icc_left he
  have hio : Ioc (T-r) T ⊆ Ioc l T := Ioc_subset_Ioc_left he
  have hft := hf.mono hi
  have hyt := sub_le_self T hr.le
  let v := fun t => j t * (deriv g t ^ 2 + c ^ 2 * g t ^ 2)
  have hv : IntegrableOn v (Ioc (T-r) T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hyt]
    have hcont : ContinuousOn (fun t => c ^ 2 * g t ^ 2) (Icc (T-r) T) :=
      continuousOn_const.mul (hft.continuousOn.pow 2)
    exact ((flux_radial_integrable hyt hft).add (hcont.intervalIntegrable_of_Icc hyt)).continuousOn_mul
      (by rw [uIcc_of_le hyt]; exact hj.mono hi)
  have hpos (t) (h : t ∈ Ioc (T-r) T) : 0 ≤ j t := by
    linarith only [hn,hw t (Ioc_subset_Icc_self h)]
  have hv0 : 0 ≤ᵐ[volume.restrict (Ioc (T-r) T)] v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact mul_nonneg (hpos t h) (by positivity)
  have htr := flux_terminal_trace hr hc0 hcr (hj.mono hi) hn hw hft
  rw [intervalIntegral.integral_of_le hyt] at htr
  have hreal : f (γ T) ^ 2 * s (γ T) * c ^ 2 * j T ≤
      4/b * ∫ t in Ioc (T-r) T, v t := by
    rw [hs,div_mul_eq_mul_div,le_div_iff₀ hb0]
    refine le_trans (le_of_eq ?_) htr
    unfold r
    simp only [Function.comp_apply]
    ring
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4/b),ofReal_integral_eq_lintegral_ofReal hv hv0] at h
  refine h.trans (mul_le_mul_right (le_trans ?_ (lintegral_mono_set hio)) _)
  apply lintegral_mono_ae
  filter_upwards [ae_mono (Measure.restrict_mono hio le_rfl) hd,
    ae_restrict_mem measurableSet_Ioc] with t hdt hmem
  unfold v
  rw [ENNReal.ofReal_mul (hpos t hmem),mul_comm]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)) _
  · exact sq_le_sq.mpr (hdt.trans (le_abs_self _))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0
    (hstar t (Ioc_subset_Icc_self hmem)) 2) (sq_nonneg _)

end RemovableSingularityLean.IntrinsicFlux
