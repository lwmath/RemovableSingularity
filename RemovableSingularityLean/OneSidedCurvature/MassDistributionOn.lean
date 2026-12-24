/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
public import RemovableSingularityLean.OneSidedCurvature.MassBands
public import RemovableSingularityLean.OneSidedCurvature.MassPowers
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-!
# Inverse moments of the curvature radius

§4 and §6. Integrate the distribution bound on dyadic layers.
The threshold and constants precede the surface and measure. Measurable
supersets of the tails suffice for both the fixed and relative radii.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal

theorem mass_distribution_on {p q a C : ℝ} (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : Set E3} {r : E3 → ℝ} {μ : Measure E3} {M : ℝ≥0∞},
      (∀ x ∈ D, 0 < r x) → μ D ≤ M →
      (∀ t ∈ Ioc 0 a, μ {x ∈ D | r x < t} ≤ ENNReal.ofReal (C * t ^ q) * M) →
      (∫⁻ x in D, ENNReal.ofReal (r x ^ (-p)) ∂μ) ≤ ENNReal.ofReal B * M := by
  obtain ⟨B,hB,hpow⟩ := mass_dyadic_powers hp hpq ha hC
  refine ⟨a ^ (-p) + B,by positivity,?_⟩
  intro D r μ M hr hm htail
  let t (n : ℕ) := a / 2 ^ n
  let U (n : ℕ) := {x ∈ D | r x < t n}
  let b (n : ℕ) := ENNReal.ofReal (t (n + 1) ^ (-p))
  let f (n : ℕ) := (toMeasurable μ (U n)).indicator (fun _ => b n)
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hpt (x) (hx : x ∈ D) : ENNReal.ofReal (r x ^ (-p)) ≤
      ENNReal.ofReal (a ^ (-p)) + ∑' n, f n x := by
    rcases lt_or_ge (r x) a with h | h
    · obtain ⟨n,hn,hle⟩ := mass_dyadic_band ha (hr x hx) hp h
      have he : x ∈ toMeasurable μ (U n) := subset_toMeasurable _ _ ⟨hx,hn⟩
      have hh : ENNReal.ofReal (r x ^ (-p)) ≤ f n x := by
        unfold f
        rw [indicator_of_mem he]
        exact ENNReal.ofReal_le_ofReal hle
      exact hh.trans ((le_tsum (fun i => f i x) n).trans (le_add_of_nonneg_left bot_le))
    exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos ha h (neg_nonpos.mpr hp.le))).trans (le_add_of_nonneg_right bot_le)
  have hi (n) : (∫⁻ x in D, f n x ∂μ) ≤ b n * ENNReal.ofReal (C * t n ^ q) * M := by
    refine (setLIntegral_le_lintegral D (f n)).trans ?_
    unfold f
    rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable,
      mul_assoc]
    have ht : t n ∈ Ioc 0 a :=
      ⟨div_pos ha (by positivity),div_le_self ha.le (one_le_pow₀ one_le_two)⟩
    exact mul_le_mul_right (htail (t n) ht) _
  have hmeas : Measurable (fun x => ENNReal.ofReal (a ^ (-p)) + ∑' n, f n x) :=
    measurable_const.add (Measurable.tsum hf)
  refine (setLIntegral_mono hmeas hpt).trans ?_
  rw [lintegral_add_left measurable_const,setLIntegral_const,
    lintegral_tsum (fun i => (hf i).aemeasurable),
    ENNReal.ofReal_add (by positivity) hB,add_mul]
  refine add_le_add (mul_le_mul_right hm _) ((tsum_le_tsum hi).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left hpow _

end RemovableSingularityLean.OneSidedCurvature
