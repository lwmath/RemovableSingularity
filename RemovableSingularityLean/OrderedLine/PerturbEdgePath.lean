/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbTests
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The two edge averages along a path of atoms

The comparison constant is chosen from the unscaled kernel before
specifying any path, vector labels, scale or bandwidth.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

/-- The kernel with center `L` and bandwidth `J` in the perturbation lemma. -/
@[expose] noncomputable def scaledKernel (k : ℝ → ℝ) (L J v : ℝ) : ℝ :=
  k ((v - L) / J) / J

theorem continuous_scaledKernel {k : ℝ → ℝ} (hk : Continuous k) (L J : ℝ) :
    Continuous (scaledKernel k L J) :=
  (hk.comp ((continuous_id'.sub continuous_const).div_const J)).div_const J

/-- The vector drop average and the edge operator are uniformly Lipschitz.
Only the ordered labeling, the bounds on the logarithmic speeds, and the
fixed vectors enter the hypotheses on the path. -/
theorem vectorDrop_and_edge_path_le {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (-1) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] {s : Finset ι} {i : ι} {D : Set ℝ} {β θ J : ℝ}
      {P : ℝ → ι → ℝ} {M : ℝ → ℝ → ℝ} {V Y : ℝ → ℝ → E},
      Convex ℝ D → i ∈ s → (∀ t ∈ D, Set.InjOn (P t) s) →
      (∀ t ∈ D, ∀ z ∈ s.image (P t), 0 < M t z) →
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
      0 < θ → θ ≤ 1 → 1 ≤ J →
      ∀ L T : ℝ, ∀ a ∈ D, ∀ b ∈ D,
        let g := scaledKernel k L J
        ‖vectorDropAverage (s.image (P a)) (M a) g θ T (Y a) (P a i) -
          vectorDropAverage (s.image (P b)) (M b) g θ T (Y b) (P b i)‖ ≤ C * β * |a - b| ∧
        |edgeAverage (s.image (P a)) (M a) g θ T (fun _ _ => Y a) (V a) (P a i) -
          edgeAverage (s.image (P b)) (M b) g θ T (fun _ _ => Y b) (V b) (P b i)| ≤
            C * β * |a - b| := by
  obtain ⟨C, hC, h⟩ := exists_edgeFactor_bound hk
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)
  refine ⟨1664 * C, by positivity, ?_⟩
  intro ι E _ _ _ s i D β θ J P M V Y hD hi hP hM ho hβ hmass hdist hV hV' hY hY'
    hθ hθ' hJ L T a ha b hb g
  have he {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f D ∧
      ∀ t ∈ D, |derivWithin f D t| ≤ β) : |f a - f b| ≤ β * |a - b| := by
    have hh := hD.norm_image_sub_le_of_norm_derivWithin_le hf.1
      (C := β) (fun t ht => by rw [Real.norm_eq_abs]; exact hf.2 t ht) hb ha
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hh
  obtain ⟨hR, hR'⟩ := h L J hJ
  rw [mul_assoc (1664 * C)]
  exact vectorDrop_and_edge_perturb hi (hP a ha) (hP b hb) (hM a ha) (hM b hb)
    (mul_nonneg hβ (abs_nonneg _)) (ho a ha b hb)
    (fun j hj => he (hmass j hj)) (fun j hj h => he (hdist j hj h))
    (hV a ha) (hV' a ha b hb) (hY a ha) (hY' a ha b hb)
    hJ hθ hθ' hC hR hR' (continuous_scaledKernel hk.continuous L J)
    (edgeProfile_mul_factor hs L J) T

end RemovableSingularityLean.OrderedLine
