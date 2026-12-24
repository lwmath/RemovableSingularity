/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSwitchSum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection of the physical exchange sum

§6 and §7. Reversing the normal interchanges
the two entering atoms. Their jump directions have opposite signs,
their two bias fractions are complementary and Fubini interchanges
the mass coordinates of the rectangle.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory OrderedLine Finset
open scoped RealInnerProductSpace

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ

variable {s : Finset ℝ} {a m g : ℝ → ℝ} {T : ℝ}

@[expose] noncomputable def bandCubeRectangle (g : ℝ → ℝ) (θ d σ r t : ℝ) : ℝ :=
  ∫ u in Ioc 0 r, ∫ v in Ioc 0 t, g (-log ((σ + u + v) * d ^ θ)) / (σ + u + v) ^ 2

private theorem band_cube_rectangle_swap (hg : Continuous g) {d σ : ℝ}
    (hd : 0 < d) (hσ : 0 < σ) (θ r t : ℝ) :
    bandCubeRectangle g θ d σ r t = bandCubeRectangle g θ d σ t r := by
  let f := fun u v => g (-log ((σ + u + v) * d ^ θ)) / (σ + u + v) ^ 2
  have hc : ContinuousOn (Function.uncurry f) (Icc 0 r ×ˢ Icc 0 t) := by
    intro p hp
    have h : 0 < σ + p.1 + p.2 := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hσ hp.1.1) hp.2.1
    have hv : ContinuousAt (fun z : ℝ × ℝ => σ + z.1 + z.2) p :=
      (continuousAt_const.add continuousAt_fst).add continuousAt_snd
    exact ((hg.continuousAt.comp ((hv.mul continuousAt_const).log
      (mul_pos h (rpow_pos_of_pos hd θ)).ne').neg).div
      (hv.pow 2) (pow_ne_zero 2 h.ne')).continuousWithinAt
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold bandCubeRectangle
  refine (integral_integral_swap hi).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ =>
    setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  unfold f
  rw [add_right_comm σ u v]

/-- Exchange sum evaluated before passing to signed distances. -/
@[expose] noncomputable def bandCubeSwitch (s : Finset ℝ) (a m g : ℝ → ℝ)
    (θ T : ℝ) (P : Bilin) (Y : ℝ → E3) : ℝ :=
  ∑ y ∈ s, ∑ z ∈ s,
    let d := a y - a z
    let u := (0 - a z)/d
    let v := Y y - Y z
    let σ := ∑ b ∈ s with a z < a b ∧ a b < a y, m b
    if 0 < a y ∧ a z < 0 ∧ u ∈ Ioo (1/4:ℝ) (3/4) ∧ d < T then
      2 * u * (1-u) * P v v * bandCubeRectangle g θ d σ (m y) (m z)
    else 0

theorem band_cube_switch_sign (hg : Continuous g) (hz : 0 ∈ s) (ha : a 0 = 0)
    (hm : ∀ y ∈ s, 0 ≤ m y) (hm₀ : 0 < m 0)
    (θ T : ℝ) (P : Bilin) (Y : ℝ → E3) :
    bandCubeSwitch s (-a) m g θ T P Y = bandCubeSwitch s a m g θ T P Y := by
  unfold bandCubeSwitch
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [Pi.neg_apply,neg_sub_neg,neg_lt_neg_iff,neg_pos,neg_lt_zero]
  by_cases hy : 0 < a y
  · by_cases hz' : a z < 0
    · have hd := sub_pos.mpr (hz'.trans hy)
      let u := (0 - a z)/(a y - a z)
      have hu : (0 - -a y)/(a y - a z) = 1-u := by
        unfold u
        rw [← div_self hd.ne',← sub_div]
        congr 1
        ring
      have he : 1-u ∈ Ioo (1/4:ℝ) (3/4) ↔ u ∈ Ioo (1/4:ℝ) (3/4) := by
        simp only [Set.mem_Ioo]
        constructor <;> intro H <;> constructor <;> linarith
      have hσ : 0 < ∑ b ∈ s with a z < a b ∧ a b < a y, m b := by
        exact Finset.sum_pos' (fun b hb => hm b (mem_filter.mp hb).1)
          ⟨0,mem_filter.mpr ⟨hz,by rw [ha];exact ⟨hz',hy⟩⟩,hm₀⟩
      have hmass : (s.filter (fun b => a b < a y ∧ a z < a b)) =
          s.filter (fun b => a z < a b ∧ a b < a y) := filter_congr fun _ _ => and_comm
      rw [hu,hmass,band_cube_rectangle_swap hg hd hσ θ (m z) (m y),
        ← neg_sub (Y y) (Y z),map_neg,map_neg,neg_apply,neg_neg,sub_sub_cancel]
      simp only [hy,hz',true_and,he]
      unfold u
      split
      · ring
      rfl
    simp [hz']
  simp [hy]

end RemovableSingularityLean.Weights
