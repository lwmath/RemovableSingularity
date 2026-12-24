/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialDensity
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith

/-!
# Total mass on a padded logarithmic band

§6. The original band has mass one. The part
outside it lies in the tail and contributes at most one more.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory Real Set LocalGeometry
open scoped ENNReal

theorem initial_padded {S : Set E3} {α ε M b : ℝ} (hs : embedded_surface S)
    (he : 0 ≤ ε) (hM : 0 ≤ M) (hpos : 0 < initialMass S α ε M)
    (hw : (∫ x in S ∩ initialBand M 0, initialWeight S α ε M x ∂radialMeasure) = 1)
    (hi : IntegrableOn (initialWeight S α ε M) (S ∩ initialBand M 0) radialMeasure)
    (ht : ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
      IntegrableOn (initialWeight S α ε M) (S ∩ A) radialMeasure ∧
      ((∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ A, initialWeight S α ε M x ∂radialMeasure) ≤ exp (-ε * M / 5))) :
    (∫⁻ x in S ∩ initialBand M b, ENNReal.ofReal (initialWeight S α ε M x) ∂radialMeasure) ≤ 2 := by
  let A := initialBand M b \ initialBand M 0
  have hm : MeasurableSet A := (initial_band_measurable M b).diff (initial_band_measurable M 0)
  obtain ⟨hiA, hb⟩ := ht A hm sdiff_subset
  have htail : (∫ x in S ∩ A, initialWeight S α ε M x ∂radialMeasure) ≤ 1 := by
    refine (hb ?_).trans (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hM) (by norm_num)))
    intro x hx
    by_contra! h
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    exact hx.2 ⟨hx.1.1, by linarith only [hl, hM], by linarith only [hu, hM]⟩
  have hn (x : E3) : 0 ≤ initialWeight S α ε M x :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (rpow_nonneg (norm_nonneg _) _)) (exp_pos _).le
  have hsub : S ∩ initialBand M b ⊆ (S ∩ initialBand M 0) ∪ (S ∩ A) := by
    rintro x ⟨hx, hx'⟩
    by_cases h : x ∈ initialBand M 0
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, hx', h⟩
  have hd : Disjoint (S ∩ initialBand M 0) (S ∩ A) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2.2 hx.2
  refine (lintegral_mono_set hsub).trans ?_
  rw [lintegral_union ((measurableSet_gap_surface hs).inter hm) hd,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ← ofReal_integral_eq_lintegral_ofReal hiA (ae_of_all _ hn), hw]
  exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail)).trans_eq (by norm_num)

end RemovableSingularityLean.Weights
