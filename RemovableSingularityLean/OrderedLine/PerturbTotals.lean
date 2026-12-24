/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing both sides of the entry sum

The ordered labels split into right and left groups with opposite
translations in bias. Their integrals add to the full tested sum.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s A : Finset ι} {i : ι} {p q : ι → ℝ} {m n R : ℝ → ℝ} {V W : ℝ → E}
  {F : ι → E → G} {δ θ L J C : ℝ}

private theorem side_entryTime_injective
    (hs : (∀ j ∈ A, p i < p j) ∨ (∀ j ∈ A, p j < p i)) (u : Bias) :
    Set.InjOn (fun y => entryTime (p i) y u) (A.image p) := by
  intro a ha b hb he
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
  change entryTime (p i) (p j) u = entryTime (p i) (p l) u at he
  rcases hs with h | h
  · rw [entryTime, entryTime, ite_eq_left (h _ hj), ite_eq_left (h _ hl),
      div_left_inj₀ (sub_pos.mpr (bias_lt_one u)).ne'] at he
    exact sub_left_injective he
  · rw [entryTime, entryTime, ite_eq_right (h _ hj).not_gt, ite_eq_right (h _ hl).not_gt,
      div_left_inj₀ (bias_pos u).ne'] at he
    exact sub_right_injective he

variable [DecidableEq ι]

theorem testedPart_erase_perturb (hi : i ∈ s)
    (hp : Set.InjOn p s) (hq : Set.InjOn q s)
    (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
    (hδ : 0 ≤ δ) (ho : ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ q a < q b)
    (hw : ∀ z ∈ s, |log (m (p z)) - log (n (q z))| ≤ δ)
    (hd : ∀ z ∈ s, z ≠ i → |log |p z - p i| - log (|q z - q i|)| ≤ δ)
    (hV : ∀ z ∈ s, ‖V (p z)‖ ≤ 1) (hVW : ∀ z ∈ s, V (p z) = W (q z))
    (hF : ∀ j ∈ s.erase i, Continuous (F j))
    (hF₀ : ∀ j ∈ s.erase i, ∀ z, ‖z‖ ≤ 1 → ‖F j z‖ ≤ 2)
    (hLip : ∀ j ∈ s.erase i, ∀ a b, ‖F j a - F j b‖ ≤ ‖a - b‖)
    (hJ : 1 ≤ J) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hC : 0 ≤ C)
    (hR : ∀ a, |R a| ≤ C) (hR' : ∀ a b, |R a - R b| ≤ C * |a - b|)
    (hk : Continuous (fun z => edgeProfile L J z * R z)) (T : ℝ) :
    let k := fun z => edgeProfile L J z * R z
    ‖(∫ u, testedPart s (s.erase i) i p m k θ T V F u ∂biasMeasure) -
      ∫ u, testedPart s (s.erase i) i q n k θ T W F u ∂biasMeasure‖ ≤ 1664 * C * δ := by
  intro k
  let A := (s.erase i).filter (fun j => p i < p j)
  let B := (s.erase i).filter (fun j => ¬ p i < p j)
  have hA : A ⊆ s.erase i := filter_subset _ _
  have hB : B ⊆ s.erase i := filter_subset _ _
  have hA' := hA.trans (erase_subset i s)
  have hB' := hB.trans (erase_subset i s)
  have ha (j : ι) (hj : j ∈ A) := (mem_filter.mp hj).2
  have hb (j : ι) (hj : j ∈ B) : p j < p i :=
    (le_of_not_gt (mem_filter.mp hj).2).lt_of_ne (fun he =>
      (mem_erase.mp (hB hj)).1 (hp (hB' hj) hi he))
  have ha' (j : ι) (hj : j ∈ A) := (ho i hi j (hA' hj)).mp (ha j hj)
  have hb' (j : ι) (hj : j ∈ B) := (ho j (hB' hj) i hi).mp (hb j hj)
  obtain ⟨h₁, h₂, he⟩ := testedPart_perturb hi hA' (fun h => notMem_erase i s (hA h)) hp hm hV
    (fun j h => hF j (hA h)) (fun j h => hF₀ j (hA h)) hJ hθ hC hR hk hq hn hδ ho hw hd hVW
    (fun j h => hLip j (hA h)) hθ' hR' T (abs_of_nonneg hδ).le
    (side_entryTime_injective (Or.inl ha)) (side_entryTime_injective (Or.inl ha'))
    (fun _ _ h j hj => by rw [delaysSide, ite_eq_left (ha j hj)]; exact h)
  obtain ⟨h₃, h₄, he'⟩ := testedPart_perturb hi hB' (fun h => notMem_erase i s (hB h)) hp hm hV
    (fun j h => hF j (hB h)) (fun j h => hF₀ j (hB h)) hJ hθ hC hR hk hq hn hδ ho hw hd hVW
    (fun j h => hLip j (hB h)) hθ' hR' T (show |-δ| ≤ δ by rw [abs_neg, abs_of_nonneg hδ])
    (side_entryTime_injective (Or.inr hb)) (side_entryTime_injective (Or.inr hb'))
    (fun _ _ h j hj => by rw [delaysSide, ite_eq_right (hb j hj).not_gt]; linarith only [h])
  have heq (r : ι → ℝ) (w : ℝ → ℝ) (Z : ℝ → E) (u : Bias) :
      testedPart s (s.erase i) i r w k θ T Z F u =
        testedPart s A i r w k θ T Z F u + testedPart s B i r w k θ T Z F u :=
    (sum_filter_add_sum_filter_not (s.erase i) (fun j => p i < p j) _).symm
  simp_rw [heq]
  unfold k
  rw [integral_add h₁ h₃, integral_add h₂ h₄, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add he he').trans_eq (by ring))

end RemovableSingularityLean.OrderedLine
