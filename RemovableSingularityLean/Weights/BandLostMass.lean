/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
public import RemovableSingularityLean.Weights.BandDiskWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Mass lost between successive counts

§6. Away from the two ends of the band, a point discarded
before the next count must lie in the transition region of the
current cutoff. Positivity allows the two costs to overlap.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory OneSidedCurvature

theorem band_lost_mass {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ} {a b : ℝ}
    (hM : 400 * ((i+1 : ℕ) : ℝ) ≤ M) (hw : ∀ x ∈ countCore S M δ i, 0 ≤ W x)
    (hi : IntegrableOn W (countCore S M δ i) radialMeasure)
    (hend : (∫ x in {x ∈ countCore S M δ i | M / 4 ≤ |logRadius x - M|},
      W x ∂radialMeasure) ≤ a)
    (hrim : (∫ x in {x ∈ countCore S M δ i | i ≠ 0 ∧
      relativeCurvatureRadius S x ≤ 2 * bandCutoff (δ i * M)}, W x ∂radialMeasure) ≤ b) :
    (∫ x in countCore S M δ i \ (countInterior S M δ i ∩ countBand M (i+1)),
      W x ∂radialMeasure) ≤ a + b := by
  let A := {x ∈ countCore S M δ i | M / 4 ≤ |logRadius x - M|}
  let B := {x ∈ countCore S M δ i | i ≠ 0 ∧
    relativeCurvatureRadius S x ≤ 2 * bandCutoff (δ i * M)}
  have hsub : countCore S M δ i \ (countInterior S M δ i ∩ countBand M (i+1)) ⊆ A ∪ B := by
    rintro x ⟨hx,hnot⟩
    by_cases h : M / 4 ≤ |logRadius x - M|
    · exact Or.inl ⟨hx,h⟩
    obtain ⟨hl,hu⟩ := abs_lt.mp (lt_of_not_ge h)
    have hnext : x ∈ countBand M (i+1) :=
      ⟨hx.1.2.1,by linarith only [hM,hl],by linarith only [hM,hu]⟩
    rw [Nat.cast_succ] at hM
    have hband : x ∈ initialBand M (-(100*i) - 98) :=
      ⟨hx.1.2.1,by linarith only [hM,hl],by linarith only [hM,hu]⟩
    exact Or.inr ⟨hx,fun h0 => hnot ⟨⟨⟨hx.1.1,hband⟩,Or.inl h0⟩,hnext⟩,
      le_of_not_gt fun hgt => hnot ⟨⟨⟨hx.1.1,hband⟩,Or.inr hgt⟩,hnext⟩⟩
  have hA : A ⊆ countCore S M δ i := fun _ h => h.1
  have hB : B ⊆ countCore S M δ i := fun _ h => h.1
  have hn : 0 ≤ᵐ[radialMeasure.restrict (countCore S M δ i)] W :=
    (ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const hi.aemeasurable)).mpr
      (ae_of_all _ hw)
  have he := hi.mono_set hA
  have hr := hi.mono_set hB
  refine (integral_mono_measure ((Measure.restrict_mono hsub le_rfl).trans
    (Measure.restrict_union_le A B)) ?_ (Integrable.add_measure he hr)).trans ?_
  · exact ae_add_measure_iff.mpr ⟨ae_restrict_of_ae_restrict_of_subset hA hn,
      ae_restrict_of_ae_restrict_of_subset hB hn⟩
  rw [integral_add_measure he hr]
  exact add_le_add hend hrim

end RemovableSingularityLean.Weights
