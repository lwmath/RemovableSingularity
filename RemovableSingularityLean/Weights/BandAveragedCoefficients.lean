/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoefficients

/-!
# Conservation after averaging in the bias

§6. Nonnegative coefficients sum to at most one
almost everywhere, so each field on the finite list yields
integrable interior and boundary terms.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℝ → ℝ} {a : ℝ → ℝ}

theorem band_coeff_integrable (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0)
    (V : ℝ → E) :
    Integrable (bandH k θ s a m T V) biasMeasure ∧
      Integrable (bandA k θ s i a m T V) biasMeasure := by
  obtain ⟨z,_,hz⟩ := s.exists_max_image (fun y => ‖V y‖) ⟨i,hi⟩
  obtain ⟨hH,hA⟩ := band_coefficient_measurable hk hint hθ s i a m T V
  have hh := band_coefficients hk hint hs hone hθ ht hn hm hi ha h0
  have hp (u : Bias) (y) (hy : y ∈ s) (h : y ≠ i) : 0 < entryTime 0 (a y) u :=
    entryTime_pos (fun h' => h (ha hy hi (h'.trans h0.symm))) u
  have hr (u : Bias) : entryTime 0 (a i) u = 0 := by rw [h0,entryTime_self]
  refine ⟨(integrable_const ‖V z‖).mono' hH.aestronglyMeasurable ?_,
    (integrable_const ‖V z‖).mono' hA.aestronglyMeasurable ?_⟩
  · filter_upwards [hh] with u hu
    exact (band_interior_bound hk hint hs hone hθ ht hm hi
      (r := fun y => entryTime 0 (a y) u) (hr u) hn hz).2.trans
      (mul_le_of_le_one_left (norm_nonneg _) ((le_add_of_nonneg_right hu.2.1).trans hu.2.2.2))
  filter_upwards [hh] with u hu
  exact (band_boundary_norm hk hint hn hm hi (r := fun y => entryTime 0 (a y) u) (hr u)
    (hp u) (D := V) (fun y hy _ => hz y hy)).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((le_add_of_nonneg_left hu.1).trans hu.2.2.2))

theorem band_averaged_coefficients (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0) :
    let H := ∫ u, bandH k θ s a m T (fun _ => (1:ℝ)) u ∂biasMeasure
    let A := ∫ u, bandA k θ s i a m T (fun _ => (1:ℝ)) u ∂biasMeasure
    Integrable (bandTerminal k θ s a m T) biasMeasure ∧
      0 ≤ H ∧ 0 ≤ A ∧ H + A = 1 - (∫ u, bandTerminal k θ s a m T u ∂biasMeasure) ∧
      H + A ≤ 1 := by
  intro H A
  obtain ⟨hH,hA⟩ := band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 (fun _ => (1:ℝ))
  have hh := band_coefficients hk hint hs hone hθ ht hn hm hi ha h0
  have he : Integrable (fun u => bandH k θ s a m T (fun _ => (1:ℝ)) u +
      bandA k θ s i a m T (fun _ => (1:ℝ)) u) biasMeasure := hH.add hA
  have heq : bandTerminal k θ s a m T =ᵐ[biasMeasure] fun u => 1 -
      (bandH k θ s a m T (fun _ => (1:ℝ)) u + bandA k θ s i a m T (fun _ => (1:ℝ)) u) :=
    hh.mono fun u hu => by dsimp only; rw [hu.2.2.1,sub_sub_cancel]
  have hK := ((integrable_const _).sub he).congr heq.symm
  refine ⟨hK,integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    integral_nonneg_of_ae (hh.mono fun _ h => h.2.1),?_,?_⟩
  · rw [integral_congr_ae heq,integral_sub (integrable_const _) he,
      integral_const,probReal_univ,one_smul,sub_sub_cancel,integral_add hH hA]
  have hb := integral_mono_ae he (integrable_const 1) (hh.mono fun _ h => h.2.2.2)
  rw [integral_const,probReal_univ,one_smul] at hb
  exact (integral_add hH hA).symm.trans_le hb

end RemovableSingularityLean.Weights
