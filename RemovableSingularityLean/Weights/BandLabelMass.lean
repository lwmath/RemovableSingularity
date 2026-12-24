/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelAverage
import RemovableSingularityLean.Weights.BandAveragedCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mass of the averaged label coefficients

§6. Reconstruct the boundary operator on any field
from its values on individual labels. Testing with the constant one
then bounds the total mass by the averaged conservation law.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Finset OrderedLine MeasureTheory

variable {S : Set E3} {M θ T B : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3} {s : Finset ℝ}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {W : E3 → ℝ}

private theorem band_label_data (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z) :
    let r := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (r y)
    (0 : ℝ) ∈ s ∧ Set.InjOn r s ∧ r 0 = 0 ∧ ∀ y ∈ s, 0 < m y := by
  obtain ⟨_,_,_,_,_,_,_,h0,_,ha,_,hc,_⟩ := hf
  exact ⟨h0, fun y hy b hb h => (ha y hy).symm.trans (h.trans (ha b hb)),
    ha 0 h0, fun y hy => hw _ (hc y hy).2.2.2⟩

theorem band_label_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T) (hn : ∀ v, 0 ≤ k v) (D : ℝ → E) :
    let c := fun y => bandLabelAverage s W p n a k θ T y x
    let r := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (r y)
    (∑ y ∈ s with y ≠ 0, c y • D y) = ∫ u, bandA k θ s 0 r m T D u ∂biasMeasure := by
  intro c r m
  obtain ⟨h0,ha,hz,hm⟩ := band_label_data hf hw
  let g := fun y u => bandLabel s W p n a k θ T y u x
  have hint (y) (_ : y ∈ s.filter fun b => b ≠ 0) :
      Integrable (fun u => g y u • D y) biasMeasure :=
    (band_coeff_integrable hk hi hs hone hθ ht hn hm h0 ha hz
      (fun b => if b = y then (1 : ℝ) else 0)).2.smul_const (D y)
  calc
    _ = ∑ y ∈ s with y ≠ 0, ∫ u, g y u • D y ∂biasMeasure :=
      sum_congr rfl fun y _ => (integral_smul_const (g y) (D y)).symm
    _ = ∫ u, ∑ y ∈ s with y ≠ 0, g y u • D y ∂biasMeasure :=
      (integral_finsetSum _ hint).symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      unfold bandA bandBoundary
      rw [← filter_filter, sum_filter (p := fun y => entryTime 0 (r y) u < T)]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,hne⟩ := mem_filter.mp hy
      unfold g
      rw [band_label_value hy hne]
      simp only [r, m, ite_smul, zero_smul]

theorem band_label_mass (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T) (hn : ∀ v, 0 ≤ k v) :
    let c := fun y => bandLabelAverage s W p n a k θ T y x
    (∀ y ∈ s, y ≠ 0 → 0 ≤ c y) ∧ (∑ y ∈ s with y ≠ 0, c y) ≤ 1 := by
  intro c
  obtain ⟨h0,ha,hz,hm⟩ := band_label_data hf hw
  constructor
  · intro y hy hne
    refine integral_nonneg fun u => ?_
    rw [band_label_value hy hne]
    split
    · exact band_jump_nonneg hk hi hn hm h0 (r := fun b => entryTime 0 (a b x) u)
        (by rw [show a 0 x = 0 from hz, entryTime_self])
        (fun b hb h => entryTime_pos (fun e => h (ha hb h0 (e.trans hz.symm))) u) hy hne
    · exact le_rfl
  have he := band_label_sum hf hw hk hi hs hone hθ ht hn (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at he
  obtain ⟨_,hH,_,_,hA⟩ := band_averaged_coefficients hk hi hs hone hθ ht hn hm h0 ha hz
  exact he.trans_le ((le_add_of_nonneg_left hH).trans hA)

end RemovableSingularityLean.Weights
