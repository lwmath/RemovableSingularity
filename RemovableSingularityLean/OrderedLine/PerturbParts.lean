/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbCompare
public import RemovableSingularityLean.OrderedLine.PerturbBias
import Mathlib.Tactic.Linarith

/-!
# Summing tested entries on one side of the center

A common translation delays all the labels on one fixed side. The
comparison integral is bounded by four because the admission levels
of that side are pairwise disjoint, even at a simultaneous entry.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {ι E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s A : Finset ι} {i : ι} {p q : ι → ℝ} {m n R : ℝ → ℝ} {V W : ℝ → E}
  {F : ι → E → G} {δ ε θ L J C : ℝ} {u v : Bias}

/-- Contributions of the indicated labels with tests evaluated at
the interpolated mean. -/
@[expose] noncomputable def testedPart (s A : Finset ι) (i : ι)
    (p : ι → ℝ) (m k : ℝ → ℝ) (θ T : ℝ) (V : ℝ → E) (F : ι → E → G) (u : Bias) : G :=
  ∑ j ∈ A, testedEntry (s.image p) m k θ T (p i) (p j) V (F j) u

/-- Scalar comparison sum over the same labels. -/
@[expose] noncomputable def profilePart (s A : Finset ι) (i : ι)
    (p : ι → ℝ) (m : ℝ → ℝ) (L J θ T : ℝ) (u : Bias) : ℝ :=
  ∑ j ∈ A, entryDrop (s.image p) m (edgeProfile L J) θ T (p i) (p j) u

variable (hi : i ∈ s) (hA : A ⊆ s) (hiA : i ∉ A)
  (hp : Set.InjOn p s) (hm : ∀ z ∈ s.image p, 0 < m z)
  (hV : ∀ z ∈ s, ‖V (p z)‖ ≤ 1) (hF : ∀ j ∈ A, Continuous (F j))
  (hF₀ : ∀ j ∈ A, ∀ z, ‖z‖ ≤ 1 → ‖F j z‖ ≤ 2)
  (hJ : 1 ≤ J) (hθ : 0 < θ) (hC : 0 ≤ C) (hR : ∀ a, |R a| ≤ C)
  (hk : Continuous (fun z => edgeProfile L J z * R z))

include hi hA hiA hp hm hV hF hF₀ hJ hθ hC hR hk in
private theorem testedPart_bounds (T : ℝ)
    (hinj : ∀ u : Bias, Set.InjOn (fun y => entryTime (p i) y u) (A.image p)) :
    let P := profilePart s A i p m L J θ T
    let H := testedPart s A i p m (fun a => edgeProfile L J a * R a) θ T V F
    Integrable P biasMeasure ∧ (∀ u, 0 ≤ P u ∧ P u ≤ 4) ∧
      Integrable H biasMeasure ∧ ∀ u, ‖H u‖ ≤ 2 * C * P u := by
  intro P H
  have hpi := mem_image_of_mem p hi
  have hJ' := zero_lt_one.trans_le hJ
  have hg := continuous_edgeProfile L J
  have hgi := integrable_edgeProfile hJ' L
  have hg₀ (a : ℝ) : 0 ≤ edgeProfile L J a := (edgeProfile_pos hJ' L a).le
  have hj (j : ι) (hj : j ∈ A) := mem_image_of_mem p (hA hj)
  have hn (j : ι) (hj : j ∈ A) : p j ≠ p i :=
    fun e => hiA ((hp (hA hj) hi e) ▸ hj)
  have hV' : ∀ z ∈ s.image p, ‖V z‖ ≤ 1 := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
    exact hV l hl
  refine ⟨integrable_finsetSum _ (fun j h =>
    integrable_entryDrop hm hpi (hj j h) (hn j h) hg hgi hg₀ θ T), ?_,
    integrable_finsetSum _ (fun j h =>
      integrable_testedEntry hm hpi (hj j h) (hn j h) hg hg₀ hC hR hV' (hF j h) (hF₀ j h)
        hgi hk θ T), ?_⟩
  · intro u
    constructor
    · refine sum_nonneg fun j h => ?_
      rw [← integral_fractionalDrop hm (hj j h)]
      exact setIntegral_nonneg measurableSet_Ioc fun _ hr =>
        fractionalDrop_nonneg hm hpi (hj j h) (hn j h) hg₀ θ T u hr.1.le
    · have hnot : p i ∉ A.image p := by
        intro h
        obtain ⟨j, hj', e⟩ := mem_image.mp h
        exact hn j hj' e
      have h := sum_entryDrop_le hm hpi (image_mono p hA) hnot hg hgi hg₀ hθ T (hinj u)
      rw [sum_image (hp.mono (show (A : Set ι) ⊆ s from hA)), integral_edgeProfile hJ'] at h
      exact h
  · intro u
    unfold H P testedPart profilePart
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j h =>
      norm_testedEntry_le hm hpi (hj j h) (hn j h) hg hg₀ hC hR hV' (hF₀ j h) θ T u)

variable (hq : Set.InjOn q s) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hδ : 0 ≤ δ) (ho : ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ q a < q b)
  (hw : ∀ z ∈ s, |log (m (p z)) - log (n (q z))| ≤ δ)
  (hd : ∀ z ∈ s, z ≠ i → |log |p z - p i| - log (|q z - q i|)| ≤ δ)
  (hVW : ∀ z ∈ s, V (p z) = W (q z))
  (hLip : ∀ j ∈ A, ∀ a b, ‖F j a - F j b‖ ≤ ‖a - b‖)
  (hθ' : θ ≤ 1) (hR' : ∀ a b, |R a - R b| ≤ C * |a - b|)

include hi hA hiA hp hm hV hF hF₀ hJ hθ hC hR hk hq hn hδ ho hw hd hVW hLip hθ' hR' in
private theorem testedPart_shift (T : ℝ) (hδ' : δ ≤ 1 / 5)
    (hs : ∀ j ∈ A, delaysSide (p i) (p j) δ u v) :
    let k := fun z => edgeProfile L J z * R z
    ‖testedPart s A i p m k θ T V F u - testedPart s A i q n k θ T W F v‖ ≤
      10 * C * ((1 + 16 * δ) * profilePart s A i p m L J θ T u -
        profilePart s A i q n L J θ T v) := by
  intro k
  unfold testedPart profilePart
  rw [← sum_sub_distrib, mul_sum (a := 1 + 16 * δ), ← sum_sub_distrib, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
    testedEntry_shift hi (hA hj) (ne_of_mem_of_not_mem hj hiA) hp hq hm hn hδ hδ' ho hw hd
      (hs j hj) hV hVW (hF j hj) (hF₀ j hj) (hLip j hj) hJ hθ hθ' hC hR hR' hk T)

include hi hA hiA hp hm hV hF hF₀ hJ hθ hC hR hk hq hn hδ ho hw hd hVW hLip hθ' hR' in
theorem testedPart_perturb (T : ℝ) (hε : |ε| ≤ δ)
    (hip : ∀ u : Bias, Set.InjOn (fun y => entryTime (p i) y u) (A.image p))
    (hiq : ∀ u : Bias, Set.InjOn (fun y => entryTime (q i) y u) (A.image q))
    (hs : ∀ u v : Bias, (v : ℝ) = (u : ℝ) + ε → ∀ j ∈ A, delaysSide (p i) (p j) δ u v) :
    let k := fun z => edgeProfile L J z * R z
    let H := testedPart s A i p m k θ T V F
    let H' := testedPart s A i q n k θ T W F
    Integrable H biasMeasure ∧ Integrable H' biasMeasure ∧
      ‖(∫ u, H u ∂biasMeasure) - ∫ u, H' u ∂biasMeasure‖ ≤ 832 * C * δ := by
  intro k H H'
  have hW : ∀ z ∈ s, ‖W (q z)‖ ≤ 1 := fun z hz => by rw [← hVW z hz]; exact hV z hz
  obtain ⟨hP, hbP, hH, hbH⟩ :=
    testedPart_bounds hi hA hiA hp hm hV hF hF₀ hJ hθ hC hR hk T hip
  obtain ⟨hQ, hbQ, hH', hbH'⟩ :=
    testedPart_bounds hi hA hiA hq hn hW hF hF₀ hJ hθ hC hR hk T hiq
  refine ⟨hH, hH', integral_bias_shift_pair hC hδ hε hH hH' hP hQ hbP hbQ hbH hbH' ?_ ?_⟩
  · intro hδ' u v h
    exact testedPart_shift hi hA hiA hp hm hV hF hF₀ hJ hθ hC hR hk hq hn hδ ho hw hd hVW
      hLip hθ' hR' T hδ' (hs u v h)
  · intro hδ' u v h
    have hs' (j : ι) (hj : j ∈ A) : delaysSide (q i) (q j) δ u v := by
      simpa only [delaysSide, ho i hi j (hA hj)] using hs u v h j hj
    exact testedPart_shift hi hA hiA hq hn hW hF hF₀ hJ hθ hC hR hk hp hm hδ
      (fun a ha b hb => (ho a ha b hb).symm)
      (fun z hz => by rw [abs_sub_comm]; exact hw z hz)
      (fun z hz hne => by rw [abs_sub_comm]; exact hd z hz hne)
      (fun z hz => (hVW z hz).symm) hLip hθ' hR' T hδ' hs'

end RemovableSingularityLean.OrderedLine
