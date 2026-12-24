/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartDilation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area and height in a rescaled tube on the logarithmic band

§6. Use the relaxed
cutoff d ≥ λ/100 and any fixed lower bound ξ on the ratio of
physical scale to capped radius. A strict exponent gap absorbs
both the total area and any fixed positive multiple of τ.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter MeasureTheory LocalGeometry Real
open scoped ENNReal

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem tube_band_area {a b δ P : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hP : 4 * (3 / δ + 2 * a) / (b - a) < P)
    {T : Set E3} (hfin : μ T < ∞) {ξ D t : ℝ}
    (hξ : 0 < ξ) (hD : 0 < D) (ht : 0 < t) (C : ℝ) :
    ∀ᶠ M : ℝ in atTop,
      let L := δ * M
      let τ := D * exp (-(b - a) * L / 4)
      τ ∈ Ioc (0 : ℝ) t ∧ C * exp (-(b - a) * L / 2) ≤ τ ∧
      ∀ {r s ρ : ℝ} {c : E3} {S : Set E3},
        0 < r → -log r ≤ 3 * M / 2 → exp (-a * L) / 100 ≤ s / r →
        ξ * s ≤ ρ → (fun y : E3 => c + ρ • y) '' S ⊆ T →
        μ S ≤ E (τ ^ (-P)) := by
  let w := (b - a) * δ / 4
  have hw : 0 < w := div_pos (mul_pos (sub_pos.mpr hab) hδ) (by norm_num)
  let g := P * w - 3 - 2 * a * δ
  have hg : 0 < g := by
    have H := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sub_pos.mpr hab)).mp hP) hδ
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hδ.ne'] at H
    unfold g w
    linarith only [H]
  let V := (μ T).toReal + 1
  have hV : 0 < V := by unfold V; positivity
  filter_upwards [eventually_ge_atTop (max (D / t) (C / D) / w),
    eventually_ge_atTop ((log V - 2 * log (ξ / 100) + P * log D) / g)]
    with M hM hM'
  intro L τ
  have hlarge := ((div_le_iff₀' hw).mp hM).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (w * M)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlarge
  have he : τ = D / exp (w * M) := by
    unfold τ L w
    rw [show -(b - a) * (δ * M) / 4 = -((b - a) * δ / 4 * M) by ring,
      exp_neg, ← div_eq_mul_inv]
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨⟨hτ,?_⟩,?_,?_⟩
  · rw [he, div_le_iff₀ (exp_pos _)]
    exact (div_le_iff₀' ht).mp h₁
  · rw [he, show -(b - a) * L / 2 = -(w * M + w * M) by unfold L w; ring,
      exp_neg, exp_add, ← div_eq_mul_inv, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (exp_pos _)).mpr
      ((div_le_iff₀' hD).mp h₂)) (exp_pos _).le
  intro r s ρ c S hr hr' hs hρ hsub
  have hlow : ξ / 100 * exp (-a * L) * r ≤ ρ := by
    convert (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hs) hξ.le).trans hρ using 1
    ring
  have hρ' : 0 < ρ := lt_of_lt_of_le (by positivity) hlow
  have hlog := log_le_log (by positivity) hlow
  rw [log_mul (by positivity) hr.ne',log_mul (by positivity) (exp_pos _).ne',log_exp] at hlog
  have harea : V ≤ ρ ^ 2 * τ ^ (-P) := by
    apply (log_le_log_iff hV (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_rpow hτ,he,
      log_div hD.ne' (exp_pos _).ne',log_exp]
    have hgap := (div_le_iff₀' hg).mp hM'
    norm_num
    unfold g at hgap
    unfold L at hlog
    linarith only [hgap,hlog,hr']
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hρ')).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← surfaceMeasure_chart_dilation c hρ', ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine (measure_mono hsub).trans ?_
  exact (le_of_eq (ENNReal.ofReal_toReal hfin.ne).symm).trans
    (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans harea))

end RemovableSingularityLean.OneSidedCurvature
