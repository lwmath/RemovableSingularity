/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbPath
public import RemovableSingularityLean.OrderedLine.PerturbTerminal

/-!
# Path estimates and switches for the same scaled kernel

Implementation of the bounds in `perturb` (the appendix).
The fixed configuration is arbitrary. It need not occur on the path.
-/

public section

open Finset MeasureTheory Real Filter Topology

namespace RemovableSingularityLean.OrderedLine

/-- One constant depending only on the base density controls all five path
increments and the sum of the terminal drops. At each interior exchange
the jumps are opposite signed rectangle integrals. The rectangle estimate
holds with coefficient one for every nonnegative integrable test function. -/
theorem perturb_together {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {θ J T : ℝ} (hθ : 0 < θ), θ ≤ 1 →
      ∀ (hJ : 1 ≤ J) (hT : 0 < T) (L : ℝ),
      let g := scaledKernel k L J
      (∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        {s : Finset ι} {i : ι} {D : Set ℝ} {β : ℝ}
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
        ∀ a (ha : a ∈ D), ∀ b (hb : b ∈ D),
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
          |K a - K b| ≤ C * β * |a - b|) ∧
      (∀ {s : Finset ℝ} {m : ℝ → ℝ} {x : ℝ}, (∀ z ∈ s, 0 < m z) → x ∈ s →
        (∀ {a b : ℝ} {u : Bias}, (a, b) ∈ switchPairs s x T → (u : ℝ) = (x - b) / (a - b) →
          let d := (a - b) ^ θ
          let σ := switchMass s m (a, b)
          let R := switchRectangle s m (fun v => g v + deriv g v) θ (a, b)
          Tendsto (entryDrop s m g θ T x a) (𝓝[<] u) (𝓝 (massDrop g d σ (m a))) ∧
          Tendsto (entryDrop s m g θ T x a) (𝓝[>] u) (𝓝 (massDrop g d (σ + m b) (m a))) ∧
          Tendsto (entryDrop s m g θ T x b) (𝓝[<] u) (𝓝 (massDrop g d (σ + m a) (m b))) ∧
          Tendsto (entryDrop s m g θ T x b) (𝓝[>] u) (𝓝 (massDrop g d σ (m b))) ∧
          massDrop g d σ (m a) - massDrop g d (σ + m b) (m a) = R ∧
          massDrop g d (σ + m a) (m b) - massDrop g d σ (m b) = -R) ∧
        (∀ f : ℝ → ℝ, Integrable f → (∀ v, 0 ≤ f v) →
          (∑ p ∈ switchPairs s x T, switchRectangle s m f θ p) ≤ ∫ v, f v) ∧
        (∀ {y : ℝ} {u : Bias}, y ∈ s → x < y → entryTime x y u = T →
          Tendsto (entryDrop s m g θ T x y) (𝓝[<] u) (𝓝 (terminalDrop s m g θ T x y)) ∧
          Tendsto (entryDrop s m g θ T x y) (𝓝[>] u) (𝓝 0)) ∧
        (∀ {y : ℝ} {u : Bias}, y ∈ s → y < x → entryTime x y u = T →
          Tendsto (entryDrop s m g θ T x y) (𝓝[<] u) (𝓝 0) ∧
          Tendsto (entryDrop s m g θ T x y) (𝓝[>] u) (𝓝 (terminalDrop s m g θ T x y))) ∧
        ∑ y ∈ terminalAtoms s x T, terminalDrop s m g θ T x y ≤ C) := by
  obtain ⟨C, hC, hpath⟩ := perturb_path hk hs hk₀ hone
  obtain ⟨K, hK, hbound⟩ := exists_scaledKernel_bound hk.continuous hs
  refine ⟨max C (6 * K), hC.trans (le_max_left _ _), ?_⟩
  intro θ J T hθ hθ' hJ hT L g
  constructor
  · intro ι E _ _ _ s i D β P M V Y hD hi hP hM ho hβ hmass hdist hV hV' hY hY' a ha b hb
    obtain ⟨hΦ, hH, hA, hB, hR⟩ := hpath hD hi hP hM ho hβ hmass hdist hV hV' hY hY'
      hθ hθ' hJ hT L a ha b hb
    have h : C * β * |a - b| ≤ max C (6 * K) * β * |a - b| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ) (abs_nonneg _)
    exact ⟨hΦ.trans h, hH.trans h, hA.trans h, hB.trans h, hR.trans h⟩
  · intro s m x hm hx
    have hJ' := zero_lt_one.trans_le hJ
    have hgs := scaledKernel_support hs hJ' L
    have hd : ContDiff ℝ 1 g := contDiff_scaledKernel hk L J
    have hi : Integrable g := hd.continuous.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact isCompact_Icc hgs)
    refine ⟨?_, fun _ hf hf₀ => sum_switchRectangle_le hm hx hθ T hf hf₀, ?_, ?_, ?_⟩
    · intro a b u hp hu
      obtain ⟨hab, ha, hb, _, ht⟩ := mem_filter.mp hp
      obtain ⟨has, hbs⟩ := mem_product.mp hab
      exact tendsto_entryDrop_switch hm hx hi hd θ ha hb has hbs hu ht
    · intro y u hy hxy hu
      exact tendsto_entryDrop_terminal_right hm hx hd.continuous hi hy hxy θ hu
    · intro y u hy hyx hu
      exact tendsto_entryDrop_terminal_left hm hx hd.continuous hi hy hyx θ hu
    · exact (sum_terminalDrop_le hm hx hd.continuous hi θ hT hJ hK
        (L := L) (fun _ hv => hgs hv) (hbound L J hJ')).trans (le_max_right _ _)

end RemovableSingularityLean.OrderedLine
