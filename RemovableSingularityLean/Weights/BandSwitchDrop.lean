/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.PerturbDrop
public import RemovableSingularityLean.OrderedLine.PerturbRectangles
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Change in the positive entry at a switch

§6. At a simultaneous entry, the drop in the positive
atom's coefficient is the mixed difference at the four mass corners.
The ray formula splits this difference into the rectangles for the
kernel and its derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset MeasureTheory Real OrderedLine

@[expose] noncomputable def bandSwitchDrop (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  massDrop k ((p.1 - p.2) ^ θ) (switchMass s m p) (m p.1) -
    massDrop k ((p.1 - p.2) ^ θ) (switchMass s m p + m p.2) (m p.1)

variable {s : Finset ℝ} {m k g : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ}

theorem band_switch_drop (hm : ∀ z ∈ s, 0 < m z) (hx : (0 : ℝ) ∈ s)
    (hp : p ∈ switchPairs s 0 T) (hk : ContDiff ℝ 1 k) (hi : Integrable k)
    (hd : Integrable (deriv k)) (θ : ℝ) :
    bandSwitchDrop s m k θ p = switchRectangle s m k θ p +
      switchRectangle s m (deriv k) θ p := by
  obtain ⟨hp',h₁,h₂,_⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp'
  have hσ : 0 < switchMass s m p :=
    sum_pos (fun z hz => hm z (mem_filter.mp hz).1)
      ⟨0,mem_filter.mpr ⟨hx,h₂,h₁⟩⟩
  have he : bandSwitchDrop s m k θ p = switchRectangle s m (k + deriv k) θ p :=
    massDrop_mixed hk hi hσ (rpow_pos_of_pos (sub_pos.mpr (h₂.trans h₁)) θ)
      (hm _ ha).le (hm _ hb).le
  obtain ⟨hi₁,he₁⟩ := switchRectangle_formula hm hx θ hp hi
  obtain ⟨hi₂,he₂⟩ := switchRectangle_formula hm hx θ hp hd
  rw [he,(switchRectangle_formula hm hx θ hp (hi.add hd)).2,he₁,he₂,← integral_add hi₁ hi₂]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ =>
    integral_add hi.integrableOn hd.integrableOn

theorem band_switch_abs (hm : ∀ z ∈ s, 0 < m z) (hx : (0 : ℝ) ∈ s)
    (hp : p ∈ switchPairs s 0 T) (hg : Integrable g) (θ : ℝ) :
    |switchRectangle s m g θ p| ≤ switchRectangle s m (fun x => |g x|) θ p := by
  obtain ⟨hi,he⟩ := switchRectangle_formula hm hx θ hp hg
  obtain ⟨hi',he'⟩ := switchRectangle_formula hm hx θ hp hg.abs
  rw [he,he']
  exact abs_integral_le_integral_abs.trans
    (integral_mono hi.abs hi' (fun _ => abs_integral_le_integral_abs))

end RemovableSingularityLean.Weights
