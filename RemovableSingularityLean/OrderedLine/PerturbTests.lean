/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbTotals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The vector drop sum and edge operator as tested averages

The vector choice uses the fixed incoming vector. The scalar choice
pairs it against the deviation of the incoming value from the mean.
Both tests have norm at most two on the unit ball and are contractions.
-/

public section

open Finset MeasureTheory Real
open scoped InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι} {i : ι} {p q : ι → ℝ} {m n k R : ℝ → ℝ} {V W Y Z : ℝ → E}
  {δ θ L J C : ℝ}

/-- The vector sum of the actual one-atom drops, averaged in the bias. -/
@[expose] noncomputable def vectorDropAverage (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ T : ℝ) (Y : ℝ → E) (x : ℝ) : E :=
  ∫ u, ∑ y ∈ s with y ≠ x ∧ entryTime x y u < T,
    (∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) • Y y ∂biasMeasure

private theorem testedPart_erase_eq_sum [DecidableEq ι] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hi : i ∈ s) (hp : Set.InjOn p s)
    (m k : ℝ → ℝ) (θ T : ℝ) (V : ℝ → E) (F : ℝ → E → G) (u : Bias) :
    testedPart s (s.erase i) i p m k θ T V (fun j => F (p j)) u =
      ∑ y ∈ s.image p with y ≠ p i ∧ entryTime (p i) y u < T,
        ∫ r in Set.Ioc 0 (m y), entryDensity (s.image p) m k θ (p i) y u r •
          F y (entryMean (s.image p) m V (p i) y u r) := by
  rw [testedPart, ← filter_ne', sum_filter, sum_filter, sum_image hp]
  refine sum_congr rfl fun j hj => ?_
  by_cases hn : j = i
  · subst j
    simp
  have hn' : p j ≠ p i := fun e => hn (hp hj hi e)
  simp only [ite_eq_left hn, testedEntry, hn', ne_eq, not_false_eq_true, true_and]

theorem integral_testedPart_const [DecidableEq ι] [CompleteSpace E]
    (hi : i ∈ s) (hp : Set.InjOn p s) (m k : ℝ → ℝ) (θ T : ℝ) (V Y : ℝ → E) :
    (∫ u, testedPart s (s.erase i) i p m k θ T V (fun j _ => Y (p j)) u ∂biasMeasure) =
      vectorDropAverage (s.image p) m k θ T Y (p i) := by
  unfold vectorDropAverage
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  rw [testedPart_erase_eq_sum hi hp m k θ T V (fun y _ => Y y)]
  exact sum_congr rfl fun _ _ => integral_smul_const _ _

theorem integral_testedPart_inner [DecidableEq ι]
    (hi : i ∈ s) (hp : Set.InjOn p s) (m k : ℝ → ℝ) (θ T : ℝ) (V Y : ℝ → E) :
    (∫ u, testedPart s (s.erase i) i p m k θ T V
      (fun j z => ⟪Y (p j), V (p j) - z⟫_ℝ) u ∂biasMeasure) =
      edgeAverage (s.image p) m k θ T (fun _ _ => Y) V (p i) := by
  unfold edgeAverage
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  rw [testedPart_erase_eq_sum hi hp m k θ T V (fun y z => ⟪Y y, V y - z⟫_ℝ)]
  simp only [WithTop.coe_lt_coe, smul_eq_mul]

private theorem inner_test_le {v y z : E} (hv : ‖v‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖⟪y, v - z⟫_ℝ‖ ≤ 2 :=
  (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hy).trans
    ((norm_sub_le _ _).trans (by linarith only [hv, hz])))

private theorem inner_test_sub_le {y : E} (hy : ‖y‖ ≤ 1) (v a b : E) :
    ‖⟪y, v - a⟫_ℝ - ⟪y, v - b⟫_ℝ‖ ≤ ‖a - b‖ := by
  rw [← inner_sub_right, sub_sub_sub_cancel_left, norm_sub_rev a b]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hy)

/-- Both tested averages for two configurations of the same labels.
The hypotheses on `R` are supplied uniformly by `exists_edgeFactor_bound`. -/
theorem vectorDrop_and_edge_perturb [CompleteSpace E] (hi : i ∈ s)
    (hp : Set.InjOn p s) (hq : Set.InjOn q s)
    (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
    (hδ : 0 ≤ δ) (ho : ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ q a < q b)
    (hw : ∀ z ∈ s, |log (m (p z)) - log (n (q z))| ≤ δ)
    (hd : ∀ z ∈ s, z ≠ i → |log |p z - p i| - log (|q z - q i|)| ≤ δ)
    (hV : ∀ z ∈ s, ‖V (p z)‖ ≤ 1) (hVW : ∀ z ∈ s, V (p z) = W (q z))
    (hY : ∀ z ∈ s, z ≠ i → ‖Y (p z)‖ ≤ 1)
    (hYZ : ∀ z ∈ s, z ≠ i → Y (p z) = Z (q z))
    (hJ : 1 ≤ J) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hC : 0 ≤ C)
    (hR : ∀ a, |R a| ≤ C) (hR' : ∀ a b, |R a - R b| ≤ C * |a - b|)
    (hk : Continuous k) (he : ∀ z, edgeProfile L J z * R z = k z) (T : ℝ) :
    ‖vectorDropAverage (s.image p) m k θ T Y (p i) -
      vectorDropAverage (s.image q) n k θ T Z (q i)‖ ≤ 1664 * C * δ ∧
    |edgeAverage (s.image p) m k θ T (fun _ _ => Y) V (p i) -
      edgeAverage (s.image q) n k θ T (fun _ _ => Z) W (q i)| ≤ 1664 * C * δ := by
  classical
  have he' : (fun z => edgeProfile L J z * R z) = k := funext he
  have hk' : Continuous (fun z => edgeProfile L J z * R z) := by rwa [he']
  have hY' (j : ι) (hj : j ∈ s.erase i) :=
    hY j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  have hYZ' (j : ι) (hj : j ∈ s.erase i) :=
    hYZ j (mem_erase.mp hj).2 (mem_erase.mp hj).1
  constructor
  · have h := testedPart_erase_perturb hi hp hq hm hn hδ ho hw hd hV hVW
      (F := fun j _ => Y (p j)) (fun _ _ => continuous_const)
      (fun j hj _ _ => (hY' j hj).trans (by norm_num))
      (fun _ _ a b => by rw [sub_self, norm_zero]; exact norm_nonneg _)
      hJ hθ hθ' hC hR hR' hk' T
    have hh : testedPart s (s.erase i) i q n k θ T W (fun j _ => Y (p j)) =
        testedPart s (s.erase i) i q n k θ T W (fun j _ => Z (q j)) := by
      funext u
      exact sum_congr rfl fun j hj => by simp only [hYZ' j hj]
    dsimp only at h
    rw [he', hh, integral_testedPart_const hi hp, integral_testedPart_const hi hq] at h
    exact h
  · have h := testedPart_erase_perturb hi hp hq hm hn hδ ho hw hd hV hVW
      (F := fun j z => ⟪Y (p j), V (p j) - z⟫_ℝ)
      (fun _ _ => continuous_const.inner (continuous_const.sub continuous_id'))
      (fun j hj _ hz => inner_test_le (hV j (mem_erase.mp hj).2) (hY' j hj) hz)
      (fun j hj => inner_test_sub_le (hY' j hj) (V (p j)))
      hJ hθ hθ' hC hR hR' hk' T
    have hh : testedPart s (s.erase i) i q n k θ T W (fun j z => ⟪Y (p j), V (p j) - z⟫_ℝ) =
        testedPart s (s.erase i) i q n k θ T W (fun j z => ⟪Z (q j), W (q j) - z⟫_ℝ) := by
      funext u
      exact sum_congr rfl fun j hj => by simp only [hYZ' j hj, hVW j (mem_erase.mp hj).2]
    dsimp only at h
    rw [he', hh, integral_testedPart_inner hi hp, integral_testedPart_inner hi hq,
      Real.norm_eq_abs] at h
    exact h

end RemovableSingularityLean.OrderedLine
