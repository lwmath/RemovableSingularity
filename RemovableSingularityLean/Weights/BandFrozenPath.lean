/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrozenLine
import Mathlib.Tactic.NormNum

/-!
# Uniform changes of the three frozen terms in the weight update

§6. The constant precedes the line, its cardinality, the
sheets, the bandwidth, the path and the field bound.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_frozen_path (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Finset ℝ} {β B θ J T : ℝ} {P M : ℝ → ℝ → ℝ}
      {V Y : ℝ → E3}, (0:ℝ) ∈ s → (∀ t ∈ I, P t 0 = 0) →
      (∀ t ∈ I, StrictMonoOn (P t) s) →
      (∀ t ∈ I, ∀ z ∈ s.image (P t), 0 < M t z) → 0 ≤ β →
      (∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log (M t (P t j))) I t| ≤ β) →
      (∀ j ∈ s, j ≠ 0 → DifferentiableOn ℝ (fun t => log |P t j|) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log |P t j|) I t| ≤ β) →
      0 < B → (∀ j ∈ s, ‖V j‖ ≤ B) → (∀ j ∈ s, j ≠ 0 → ‖Y j‖ ≤ B) →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 < T → ∀ L : ℝ,
      let g := scaledKernel k L J
      let H := fun t => ∫ u, bandH g θ s (P t) (M t ∘ P t) T V u ∂biasMeasure
      let A := fun t => ∫ u, bandA g θ s 0 (P t) (M t ∘ P t) T Y u ∂biasMeasure
      let K := fun t => ∫ u, bandTerminal g θ s (P t) (M t ∘ P t) T u ∂biasMeasure
      ‖H 0 - H 1‖ ≤ B * (C * β) ∧ ‖A 0 - A 1‖ ≤ B * (C * β) ∧ |K 0 - K 1| ≤ C * β := by
  obtain ⟨C,hC,h⟩ := perturb_path hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro s β B θ J T P M V Y hz h0 hP hm hβ hw hd hB hv hy hθ hθ' hJ ht L g H A K
  have ha (t) (h : t ∈ I) := (hP t h).injOn
  have ho : ∀ a ∈ I, ∀ b ∈ I, ∀ j ∈ s, ∀ l ∈ s, P a j < P a l ↔ P b j < P b l :=
    fun a ha b hb j hj l hl => ((hP a ha).lt_iff_lt hj hl).trans ((hP b hb).lt_iff_lt hj hl).symm
  have hd' (j) (hj : j ∈ s) (hne : j ≠ 0) :
      DifferentiableOn ℝ (fun t => log |P t j - P t 0|) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log |P t j - P t 0|) I t| ≤ β := by
    have he : EqOn (fun t => log |P t j - P t 0|) (fun t => log |P t j|) I :=
      fun t ht => by simp only [h0 t ht,sub_zero]
    refine ⟨(hd j hj hne).1.congr he,fun t ht => ?_⟩
    rw [derivWithin_congr he (he ht)]
    exact (hd j hj hne).2 t ht
  have hu (W : ℝ → E3) (a) (ha' : a ∈ I) (b) (hb : b ∈ I) (j) (hj : j ∈ s) :
      bandFrozen s P B W a (P a j) = bandFrozen s P B W b (P b j) := by
    rw [band_frozen_at (ha a ha') W B hj,band_frozen_at (ha b hb) W B hj]
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  obtain ⟨_,hH,hA,_,hK⟩ := h (V := bandFrozen s P B V) (Y := bandFrozen s P B Y)
    (convex_Icc 0 1) hz ha hm ho hβ hw hd'
    (fun t h j hj => band_frozen_norm (ha t h) hB hj (hv _ hj)) (hu V)
    (fun t h j hj hne => band_frozen_norm (ha t h) hB hj (hy _ hj hne))
    (fun a ha b hb j hj _ => hu Y a ha b hb j hj) hθ hθ' hJ ht L 0 z 1 o
  have hc : Continuous g := continuous_scaledKernel hk.continuous L J
  have hi : Integrable g := hc.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc (scaledKernel_support hs (zero_lt_one.trans_le hJ) L))
  have he (t) (h : t ∈ I) := band_frozen_line (ha t h) (h0 t h) hz (hm t h) hc hi hB V Y θ T
  have he' (t) (h : t ∈ I) :
      K t = ∫ u, residualMass (s.image (P t)) (M t) g θ T (P t 0) u ∂biasMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall (band_line_terminal (ha t h) (h0 t h) _ _ _ ht))
  simp only [zero_sub,abs_neg,abs_one,mul_one] at hH hA hK
  refine ⟨?_,?_,?_⟩
  · unfold H
    rw [(he 0 z).1,(he 1 o).1,← smul_sub,norm_smul,Real.norm_of_nonneg hB.le]
    exact mul_le_mul_of_nonneg_left hH hB.le
  · unfold A
    rw [(he 0 z).2,(he 1 o).2,← smul_sub,norm_smul,Real.norm_of_nonneg hB.le]
    exact mul_le_mul_of_nonneg_left hA hB.le
  rw [he' 0 z,he' 1 o]
  exact hK

end RemovableSingularityLean.Weights
