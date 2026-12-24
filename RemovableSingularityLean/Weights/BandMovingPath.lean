/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrozenPath
public import RemovableSingularityLean.Weights.BandDropError

/-!
# Changes of the actual fields in the recursion

§6. First move the line with the initial fields held fixed,
then change those fields at the second endpoint. The terminal term
acts on the radial field.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_moving_path (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Finset ℝ} {β B θ J T : ℝ} {P M : ℝ → ℝ → ℝ}
      {V Y : ℝ → ℝ → E3} {R : ℝ → E3} {ρ : ℝ}, (0:ℝ) ∈ s → (∀ t ∈ I, P t 0 = 0) →
      (∀ t ∈ I, StrictMonoOn (P t) s) →
      (∀ t ∈ I, ∀ z ∈ s.image (P t), 0 < M t z) → 0 ≤ β →
      (∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log (M t (P t j))) I t| ≤ β) →
      (∀ j ∈ s, j ≠ 0 → DifferentiableOn ℝ (fun t => log |P t j|) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log |P t j|) I t| ≤ β) →
      0 < B → (∀ j ∈ s, ‖V 0 j‖ ≤ B) → (∀ j ∈ s, j ≠ 0 → ‖Y 0 j‖ ≤ B) →
      ‖R 0‖ ≤ B → 0 ≤ ρ → (∀ j ∈ s, ‖V 0 j - V 1 j‖ ≤ ρ) →
      (∀ j ∈ s, j ≠ 0 → ‖Y 0 j - Y 1 j‖ ≤ ρ) → ‖R 0 - R 1‖ ≤ ρ →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 < T → ∀ L : ℝ,
      let g := scaledKernel k L J
      let H := fun t => ∫ u, bandH g θ s (P t) (M t ∘ P t) T (V t) u ∂biasMeasure
      let A := fun t => ∫ u, bandA g θ s 0 (P t) (M t ∘ P t) T (Y t) u ∂biasMeasure
      let K := fun t => ∫ u, bandTerminal g θ s (P t) (M t ∘ P t) T u ∂biasMeasure
      ‖H 0 - H 1‖ ≤ B * (C * β) + ρ ∧ ‖A 0 - A 1‖ ≤ B * (C * β) + ρ ∧
        ‖K 0 • R 0 - K 1 • R 1‖ ≤ B * (C * β) + ρ := by
  obtain ⟨C,hC,h⟩ := band_frozen_path hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro s β B θ J T P M V Y R ρ hz h0 hP hm hβ hw hd hB hv hy hr hρ dv dy dr
    hθ hθ' hJ ht L g H A K
  obtain ⟨hH,hA,hK⟩ := h hz h0 hP hm hβ hw hd hB hv hy hθ hθ' hJ ht L
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have ha := (hP 1 o).injOn
  have hp (y) (hy : y ∈ s) : 0 < (M 1 ∘ P 1) y := hm 1 o _ (mem_image_of_mem _ hy)
  have hc : Continuous g := continuous_scaledKernel hk.continuous L J
  have hj := zero_lt_one.trans_le hJ
  have hsup := scaledKernel_support hs hj L
  have hi : Integrable g := hc.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc hsup)
  have hb : Function.support g ⊆ Iic (L+J) := fun _ h => (hsup h).2
  have h1 : ∫ v, g v = 1 := (integral_scaledKernel hj k L).trans hone
  have h2 : ∀ v, 0 ≤ g v := scaledKernel_nonneg hn hj L
  have hV := band_mean_error hc hi hb h1 hθ ht h2 hp hz ha (h0 1 o) hρ dv
  have hY := band_drop_error hc hi hb h1 hθ ht h2 hp hz ha (h0 1 o) hρ dy
  have hterm : K 1 ∈ I := (band_jump_norm hc hi hb h1 hθ ht h2 hp hz ha (h0 1 o)
    (Y := fun _ => 0) le_rfl (by simp)).2
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hH hV),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hA hY),?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K 1 • R 0) _).trans (add_le_add ?_ ?_)
  · rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul hr hK (abs_nonneg _) hB.le
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hterm.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hterm.2).trans dr

end RemovableSingularityLean.Weights
