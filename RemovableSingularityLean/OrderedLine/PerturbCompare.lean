/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbEdgeTerm
import Mathlib.Tactic.Linarith

/-!
# Shifted comparison of an entry through the terminal cutoff

An entry active at the delayed bias must already have been active
in the first configuration. Thus a change at the cutoff costs only
its original drop. Otherwise the partial mean estimate applies at
each admitted fraction.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Finset ι} {i j : ι} {p q : ι → ℝ} {m n R : ℝ → ℝ} {V W : ℝ → E}
  {F : E → G} {δ θ L J C : ℝ} {u v : Bias}

variable (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i)
  (hp : Set.InjOn p s) (hq : Set.InjOn q s)
  (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 5) (ho : ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ q a < q b)
  (hw : ∀ z ∈ s, |log (m (p z)) - log (n (q z))| ≤ δ)
  (hd : ∀ z ∈ s, z ≠ i → |log |p z - p i| - log (|q z - q i|)| ≤ δ)
  (hs : delaysSide (p i) (p j) δ u v)
  (hV : ∀ z ∈ s, ‖V (p z)‖ ≤ 1) (hVW : ∀ z ∈ s, V (p z) = W (q z))
  (hF : Continuous F) (hF₀ : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 2)
  (hLip : ∀ a b, ‖F a - F b‖ ≤ ‖a - b‖)
  (hJ : 1 ≤ J) (hθ : 0 < θ) (hθ' : θ ≤ 1)
  (hC : 0 ≤ C) (hR : ∀ a, |R a| ≤ C) (hR' : ∀ a b, |R a - R b| ≤ C * |a - b|)
  (hk : Continuous (fun z => edgeProfile L J z * R z))

include hi hj hne hp hq hm hn hδ hδ' ho hw hd hs hV hVW hF hF₀ hLip hJ hθ hθ' hC hR hR' hk in
theorem testedEntry_shift (T : ℝ) :
    let g := edgeProfile L J
    let k := fun z => g z * R z
    ‖testedEntry (s.image p) m k θ T (p i) (p j) V F u -
      testedEntry (s.image q) n k θ T (q i) (q j) W F v‖ ≤
      10 * C * ((1 + 16 * δ) * entryDrop (s.image p) m g θ T (p i) (p j) u -
        entryDrop (s.image q) n g θ T (q i) (q j) v) := by
  intro g k
  have hpi := mem_image_of_mem p hi
  have hqi := mem_image_of_mem q hi
  have hpj := mem_image_of_mem p hj
  have hqj := mem_image_of_mem q hj
  have hp' : p j ≠ p i := fun e => hne (hp hj hi e)
  have hq' : q j ≠ q i := fun e => hne (hq hj hi e)
  have hV' : ∀ z ∈ s.image p, ‖V z‖ ≤ 1 := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
    exact hV l hl
  have hg := continuous_edgeProfile L J
  have hg₀ (a : ℝ) : 0 ≤ g a := (edgeProfile_pos (zero_lt_one.trans_le hJ) L a).le
  obtain ⟨ht, ht'⟩ := delayed_entryTime hδ hp' hq' (ho i hi j hj) (hd j hj hne) hs
  by_cases hv : entryTime (q i) (q j) v < T
  · have hu := ht.trans_lt hv
    have h₁ := integrableOn_tested_fraction hm hpi hpj hp' hk θ T V hF u
    have h₂ := integrableOn_tested_fraction hn hqi hqj hq' hk θ T W hF v
    have h₃ := integrableOn_fractionalDrop hm hpi hpj hp' hg θ T u
    have h₄ := integrableOn_fractionalDrop hn hqi hqj hq' hg θ T v
    rw [testedEntry_eq_fractional hm hpj, testedEntry_eq_fractional hn hqj,
      ← integral_fractionalDrop hm hpj, ← integral_fractionalDrop hn hqj]
    unfold k g
    rw [← integral_sub h₁ h₂, ← integral_const_mul]
    have h₅ := (Integrable.const_mul h₃ (1 + 16 * δ)).sub h₄
    rw [← integral_sub (Integrable.const_mul h₃ (1 + 16 * δ)) h₄, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (h₅.const_mul (10 * C)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr₁ := mul_nonneg (hm _ hpj).le hr.1.le
    have hr₂ := mul_nonneg (hn _ hqj).le hr.1.le
    obtain ⟨hσ, hZ⟩ := delayed_entryMean_le hi hj hne hp hq hm hn hδ ho
      (fun z hz => (abs_sub_le_iff.mp (hw z hz)).1) hd hs hV hVW hr.1.le
    have hA := hF₀ _ (norm_entryMean_le hm hpi hV' hpj hp' u hr₁)
    simp only [fractionalDrop, ite_eq_left hu, ite_eq_left hv]
    exact norm_fractionalDensity_sub_le hδ hδ' hJ hθ hθ' (entryTime_pos hp' u) (entryTime_pos hq' v)
      (entryMass_pos hm hpi hp' u hr₁) (entryMass_pos hn hqi hq' v hr₂) (hm _ hpj) (hn _ hqj)
      ht' (abs_sub_le_iff.mp (hw j hj)).2 hσ L hC hR hR' hA ((hLip _ _).trans hZ)
  · rw [show testedEntry (s.image q) n k θ T (q i) (q j) W F v = 0 by rw [testedEntry, ite_eq_right hv],
      show entryDrop (s.image q) n g θ T (q i) (q j) v = 0 by rw [entryDrop, ite_eq_right hv],
      sub_zero, sub_zero]
    have h := norm_testedEntry_le hm hpi hpj hp' hg hg₀ hC hR hV' hF₀ θ T u
    have h₀ : 0 ≤ entryDrop (s.image p) m g θ T (p i) (p j) u := by
      rw [← integral_fractionalDrop hm hpj]
      exact setIntegral_nonneg measurableSet_Ioc fun _ hr =>
        fractionalDrop_nonneg hm hpi hpj hp' hg₀ θ T u hr.1.le
    refine h.trans ?_
    have he := mul_nonneg hC h₀
    linarith only [he, mul_nonneg hδ he]

end RemovableSingularityLean.OrderedLine
