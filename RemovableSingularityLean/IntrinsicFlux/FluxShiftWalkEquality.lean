/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalkIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Change of variables along oriented arclength walks

§5. Reversing the list of arcs and reflecting the
coordinate in each arc preserves the signed displacement. The two
coverage hypotheses then give the two integral inequalities.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

private theorem flux_shift_walk_reflect {ι : Type} (L : ι → ℝ) (f : ι → ℝ → ℝ≥0∞) :
    (∑' i, ∫⁻ x in Ioo 0 (L i), f i (L i - x)) = ∑' i, ∫⁻ x in Ioo 0 (L i), f i x := by
  refine tsum_congr fun i => ?_
  have h : (fun x => L i - x) '' Ioo 0 (L i) = Ioo 0 (L i) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    exact fun x hx => ⟨L i - x,⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩,sub_sub_cancel _ _⟩
  have he := (volume.measurePreserving_sub_left (L i)).setLIntegral_comp_emb
    (MeasurableEquiv.subLeft (L i)).measurableEmbedding (f i) (Ioo 0 (L i))
  rwa [h] at he

theorem flux_shift_walk_integral_eq {ι : Type} [Countable ι] {L : ι → ℝ} {R : ι → ι → Prop}
    (h₁ : ∀ i j k, R i j → R i k → j = k) (h₂ : ∀ i j k, R i k → R j k → i = j)
    (t : ℝ) (f w : ι → ℝ → ℝ≥0∞)
    (hcov : ∀ i, ∀ᵐ x : ℝ, x ∈ Ioo 0 (L i) → f i x ≠ 0 →
      ∃ p j y, FluxShiftWalk L R t p i j x y)
    (he : ∀ p i j x y, FluxShiftWalk L R t p i j x y → f i x = w j y)
    (hcov' : ∀ j, ∀ᵐ y : ℝ, y ∈ Ioo 0 (L j) → w j y ≠ 0 →
      ∃ p i x, FluxShiftWalk L R t p i j x y) :
    (∑' i, ∫⁻ x in Ioo 0 (L i), f i x) = ∑' i, ∫⁻ x in Ioo 0 (L i), w i x := by
  refine le_antisymm (flux_shift_walk_integral h₁ h₂ t f w hcov he) ?_
  rw [← flux_shift_walk_reflect L w,← flux_shift_walk_reflect L f]
  refine flux_shift_walk_integral (L := L) (R := fun i j => R j i)
    (fun i j k => h₂ j k i) (fun i j k => h₁ k i j) t
    (fun i x => w i (L i - x)) (fun i x => f i (L i - x)) ?_ ?_
  · intro j
    filter_upwards [(volume.measurePreserving_sub_left (L j)).quasiMeasurePreserving.ae
      (hcov' j)] with y hy
    intro hy' hn
    obtain ⟨p,i,x,hp⟩ := hy ⟨sub_pos.mpr hy'.2,sub_lt_self _ hy'.1⟩ hn
    refine ⟨p.reverse,i,L i - x,?_⟩
    simpa only [sub_sub_cancel] using flux_shift_walk_reverse hp
  intro p j i y x hp
  exact (he _ _ _ _ _ (flux_shift_walk_reverse hp)).symm

end RemovableSingularityLean.IntrinsicFlux
