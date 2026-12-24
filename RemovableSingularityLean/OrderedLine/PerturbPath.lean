/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbScaling
public import RemovableSingularityLean.OrderedLine.PerturbInterior
public import RemovableSingularityLean.OrderedLine.PerturbResidual
import Mathlib.Tactic.Linarith

/-!
# Uniform perturbation bounds for all five quantities

The constant is fixed by the base probability density before choosing
the labels, vectors, path, center, bandwidth or cutoff. The order
assumption is stated on all pairs of labels, equivalently preservation
of the sides and of the strict order on each side.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

/-- The five path estimates of the perturbation lemma. The proof
requires only one continuous derivative of the base density and
differentiability of the logarithmic data on the path interval. -/
theorem perturb_path {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] {s : Finset ι} {i : ι} {D : Set ℝ} {β θ J T : ℝ}
      {P : ℝ → ι → ℝ} {M : ℝ → ℝ → ℝ} {V Y : ℝ → ℝ → E},
      Convex ℝ D → ∀ (hi : i ∈ s), (∀ t ∈ D, Set.InjOn (P t) s) →
      ∀ (hM : ∀ t ∈ D, ∀ z ∈ s.image (P t), 0 < M t z),
      (∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, ∀ l ∈ s, P a j < P a l ↔ P b j < P b l) →
      0 ≤ β →
      (∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) D ∧
        ∀ t ∈ D, |derivWithin (fun t => log (M t (P t j))) D t| ≤ β) →
      (∀ j ∈ s, j ≠ i → DifferentiableOn ℝ (fun t => log |P t j - P t i|) D ∧
        ∀ t ∈ D, |derivWithin (fun t => log |P t j - P t i|) D t| ≤ β) →
      (∀ t ∈ D, ∀ j ∈ s, ‖V t (P t j)‖ ≤ 1) →
      (∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, V a (P a j) = V b (P b j)) →
      (∀ t ∈ D, ∀ j ∈ s, j ≠ i → ‖Y t (P t j)‖ ≤ 1) →
      (∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, j ≠ i → Y a (P a j) = Y b (P b j)) →
      ∀ (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J) (hT : 0 < T),
      ∀ L : ℝ, ∀ a (ha : a ∈ D), ∀ b (hb : b ∈ D),
        let g := scaledKernel k L J
        let Φ := fun t (ht : t ∈ D) => logAverage (hM t ht) (mem_image_of_mem (P t) hi) hθ
          (WithTop.coe_pos.mpr hT) (continuous_scaledKernel hk.continuous L J)
          (scaledKernel_support hs (zero_lt_one.trans_le hJ) L)
        let H := fun t => interiorAverage (s.image (P t)) (M t) g θ T (V t) (P t i)
        let A := fun t => vectorDropAverage (s.image (P t)) (M t) g θ T (Y t) (P t i)
        let B := fun t => edgeAverage (s.image (P t)) (M t) g θ T (fun _ _ => Y t) (V t) (P t i)
        let K := fun t => ∫ u, residualMass (s.image (P t)) (M t) g θ T (P t i) u ∂biasMeasure
        |Φ a ha - Φ b hb| ≤ C * β * |a - b| ∧
        ‖H a - H b‖ ≤ C * β * |a - b| ∧
        ‖A a - A b‖ ≤ C * β * |a - b| ∧
        |B a - B b| ≤ C * β * |a - b| ∧
        |K a - K b| ≤ C * β * |a - b| := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_scaledKernel_bound hk.continuous hs
  obtain ⟨C₁, hC₁, h₁⟩ := vectorDrop_and_edge_path_le hk hs
  let I := ∫ v, |deriv k v|
  have hI : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  let C := 1 + 6 * (1 + I) + 25 * C₀ + C₁
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro ι E _ _ _ s i D β θ J T P M V Y hD hi hP hM ho hβ hmass hdist hV hV' hY hY'
    hθ hθ' hJ hT L a ha b hb g Φ H A B K
  have he {c : ℝ} (hc : c ≤ C) : c * β * |a - b| ≤ C * β * |a - b| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hβ) (abs_nonneg _)
  have hJ' := zero_lt_one.trans_le hJ
  have hside := fun r hr t ht => ho r hr t ht i hi
  have hgc := continuous_scaledKernel hk.continuous L J
  have hgs := scaledKernel_support hs hJ' L
  have hgp := scaledKernel_nonneg hk₀ hJ' L
  have hgn := (integral_scaledKernel hJ' k L).trans hone
  obtain ⟨hA, hB⟩ := h₁ hD hi hP hM ho hβ hmass hdist hV hV' hY hY'
    hθ hθ' hJ L T a ha b hb
  have hC' : C₁ ≤ C := by unfold C; linarith only [hI, hC₀]
  refine ⟨?_, ?_, hA.trans (he hC'), hB.trans (he hC'), ?_⟩
  · have hh := logAverage_path_le hD hi hP hM hside hβ hmass hdist hθ hθ'
      (WithTop.coe_pos.mpr hT) hgc hgs hgp hgn ha hb
    have hc := he (show 1 ≤ C by unfold C; linarith only [hI, hC₀, hC₁])
    rw [one_mul] at hc
    exact hh.trans hc
  · refine (interiorAverage_path_le hD hi hP hM hside hβ hmass hdist hV hV'
      hθ hθ' T (contDiff_scaledKernel hk L J) hgp hgs hgn ha hb).trans (he ?_)
    rw [integral_abs_deriv_scaledKernel hJ' hk]
    unfold C
    linarith only [div_le_self hI hJ, hC₀, hC₁]
  · refine (integral_residualMass_path_le hD hi hP hM hside hβ hmass hdist θ hT hgc hgp
      hgs hJ hC₀ (h₀ L J hJ') ha hb).trans (he ?_)
    unfold C
    linarith only [hI, hC₁]

end RemovableSingularityLean.OrderedLine
