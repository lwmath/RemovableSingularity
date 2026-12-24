/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Translation on countably many arclength pieces

§5. On one level, group the pieces by the initial or
final fan. Different fans have separate arclength coordinates. A path
may revisit a fan as long as the pieces at each end are disjoint within
that fan. The weights may be arbitrary nonnegative functions.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

variable {Z ι : Type*} [Countable ι] {I J : Z → Set ℝ}
    {D : ι → Set ℝ} {i j : ι → Z} {c : ι → ℝ}

private theorem flux_shift_partition (hD : ∀ n, MeasurableSet (D n))
    (hdis : ∀ n m, n ≠ m → i n = i m → Disjoint (D n) (D m))
    (f : Z → ℝ → ℝ≥0∞) :
    (∑' n, ∫⁻ u in D n, f (i n) u) = ∑' p, ∫⁻ u in ⋃ n ∈ i ⁻¹' {p}, D n, f p u := by
  rw [← tsum_fiberwise (fun n => ∫⁻ u in D n, f (i n) u) i]
  refine tsum_congr fun p => ?_
  have hd : (i ⁻¹' {p}).PairwiseDisjoint D := by
    intro n hn m hm hne
    exact hdis n m hne (Eq.trans hn (Eq.symm hm))
  rw [lintegral_biUnion (Set.to_countable _) (fun n _ => hD n) hd]
  refine tsum_congr fun n => ?_
  rw [show i n = p from n.property]

/-- Translated pieces may cover only part of each target interval. -/
theorem flux_shift_pieces_le (hD : ∀ n, MeasurableSet (D n))
    (hsub : ∀ n, (· + c n) '' D n ⊆ J (j n))
    (hdis : ∀ n m, n ≠ m → j n = j m →
      Disjoint ((· + c n) '' D n) ((· + c m) '' D m))
    (w : Z → ℝ → ℝ≥0∞) :
    (∑' n, ∫⁻ u in D n, w (j n) (u + c n)) ≤ ∑' p, ∫⁻ u in J p, w p u := by
  let B := fun n => (· + c n) '' D n
  have hm (n) : MeasurableSet (B n) := (MeasurableEquiv.addRight (c n)).measurableSet_image.mpr (hD n)
  have he (n) : (∫⁻ u in D n, w (j n) (u + c n)) = ∫⁻ u in B n, w (j n) u :=
    (measurePreserving_add_right volume (c n)).setLIntegral_comp_emb
      (MeasurableEquiv.addRight (c n)).measurableEmbedding (w (j n)) (D n)
  simp_rw [he]
  rw [flux_shift_partition hm hdis w]
  refine tsum_le_tsum fun p => lintegral_mono_set (iUnion₂_subset fun n hn => ?_)
  rw [← show j n = p from hn]
  exact hsub n

/-- It suffices that the source pieces cover almost every point
where the source weight is nonzero. -/
theorem flux_shift_pieces_eq (hI : ∀ p, MeasurableSet (I p))
    (hD : ∀ n, MeasurableSet (D n)) (hsub : ∀ n, D n ⊆ I (i n))
    (hdis : ∀ n m, n ≠ m → i n = i m → Disjoint (D n) (D m))
    (f : Z → ℝ → ℝ≥0∞)
    (hcov : ∀ p, ∀ᵐ u : ℝ, u ∈ I p → f p u ≠ 0 → ∃ n, i n = p ∧ u ∈ D n) :
    (∑' n, ∫⁻ u in D n, f (i n) u) = ∑' p, ∫⁻ u in I p, f p u := by
  rw [flux_shift_partition hD hdis f]
  refine tsum_congr fun p => ?_
  let B := ⋃ n ∈ i ⁻¹' {p}, D n
  have hm : MeasurableSet B := MeasurableSet.biUnion (Set.to_countable _) fun n _ => hD n
  have hb : B ⊆ I p := by
    refine iUnion₂_subset fun n hn => ?_
    rw [← show i n = p from hn]
    exact hsub n
  rw [← lintegral_indicator hm,← lintegral_indicator (hI p)]
  apply lintegral_congr_ae
  filter_upwards [hcov p] with u hu
  by_cases hx : u ∈ B
  · rw [indicator_of_mem hx,indicator_of_mem (hb hx)]
  rw [indicator_of_notMem hx]
  by_cases hi : u ∈ I p
  · rw [indicator_of_mem hi]
    by_contra hn
    obtain ⟨n,he,hd⟩ := hu hi (Ne.symm hn)
    exact hx (mem_iUnion₂.mpr ⟨n,he,hd⟩)
  rw [indicator_of_notMem hi]

/-- A partially defined translation with zero extension on its
unavailable source arcs does not increase the integral. -/
theorem flux_shift_pieces (hI : ∀ p, MeasurableSet (I p))
    (hD : ∀ n, MeasurableSet (D n)) (hi : ∀ n, D n ⊆ I (i n))
    (hj : ∀ n, (· + c n) '' D n ⊆ J (j n))
    (hdis : ∀ n m, n ≠ m → i n = i m → Disjoint (D n) (D m))
    (hdis' : ∀ n m, n ≠ m → j n = j m →
      Disjoint ((· + c n) '' D n) ((· + c m) '' D m))
    (f w : Z → ℝ → ℝ≥0∞)
    (hcov : ∀ p, ∀ᵐ u : ℝ, u ∈ I p → f p u ≠ 0 → ∃ n, i n = p ∧ u ∈ D n)
    (he : ∀ n, ∀ u ∈ D n, f (i n) u = w (j n) (u + c n)) :
    (∑' p, ∫⁻ u in I p, f p u) ≤ ∑' p, ∫⁻ u in J p, w p u := by
  rw [← flux_shift_pieces_eq hI hD hi hdis f hcov]
  refine le_trans (le_of_eq ?_) (flux_shift_pieces_le hD hj hdis' w)
  exact tsum_congr fun n => setLIntegral_congr_fun (hD n) (he n)

end RemovableSingularityLean.IntrinsicFlux
