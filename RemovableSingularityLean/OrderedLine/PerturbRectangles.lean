/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbAxes
public import RemovableSingularityLean.OrderedLine.PerturbRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing mass rectangles over all interior switches

Appendix, formula `massrect`. At any fixed level and any fixed ray
there is at most one pair. This remains true if one keeps every pair
on opposite sides, without imposing the bias and cutoff restrictions.
-/

public section

open Finset MeasureTheory Real
open scoped Classical

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m g : ℝ → ℝ} {x θ T l v : ℝ} {p q : ℝ × ℝ}

/-- The horizontal and vertical mass cells of a pair, pulled back to a
window on the level axis for the given ray. -/
@[expose] noncomputable def switchWindow (s : Finset ℝ) (m : ℝ → ℝ)
    (x θ : ℝ) (p : ℝ × ℝ) (l : ℝ) : Set ℝ :=
  rayWindow (Set.Ioc (plusStart s m x p.1) (plusStart s m x p.1 + m p.1))
    (Set.Ioc (minusStart s m x p.2) (minusStart s m x p.2 + m p.2))
    ((p.1 - p.2) ^ θ) l

theorem measurableSet_switchWindow (s : Finset ℝ) (m : ℝ → ℝ) (x θ : ℝ)
    (p : ℝ × ℝ) (l : ℝ) : MeasurableSet (switchWindow s m x θ p l) :=
  measurableSet_rayWindow measurableSet_Ioc measurableSet_Ioc _ _

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hθ : 0 < θ)

include hm hθ in
private theorem switchWindow_order (hp : p ∈ switchPairs s x T) (hq : q ∈ switchPairs s x T)
    (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hvp : v ∈ switchWindow s m x θ p l)
    (hvq : v ∈ switchWindow s m x θ q l)
    (ht : p.1 - p.2 ≤ q.1 - q.2) : p = q := by
  obtain ⟨hp', hpa, hpb, _⟩ := mem_filter.mp hp
  obtain ⟨hq', hqa, hqb, _⟩ := mem_filter.mp hq
  obtain ⟨hpa', hpb'⟩ := mem_product.mp hp'
  obtain ⟨hqa', hqb'⟩ := mem_product.mp hq'
  let r := exp (-v) / (p.1 - p.2) ^ θ
  let t := exp (-v) / (q.1 - q.2) ^ θ
  have hrs : t ≤ r := div_le_div_of_nonneg_left (exp_pos _).le
    (rpow_pos_of_pos (sub_pos.mpr (hpb.trans hpa)) _)
    (rpow_le_rpow (sub_nonneg.mpr (hpb.trans hpa).le) ht hθ.le)
  have he : l * t ≤ l * r := mul_le_mul_of_nonneg_left hrs hl.1.le
  have he' : t - l * t ≤ r - l * r := by
    linarith only [mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr hl.2)]
  have ha : q.1 ≤ p.1 := by
    by_contra! h
    exact hvq.1.1.not_ge (he.trans (hvp.1.2.trans (plusStart_order hm hpa' hpa h)))
  have hb : p.2 ≤ q.2 := by
    by_contra! h
    exact hvq.2.1.not_ge (he'.trans (hvp.2.2.trans (minusStart_order hm hpb' hpb h)))
  exact Prod.ext (by linarith only [ha, hb, ht]) (by linarith only [ha, hb, ht])

include hm hθ in
theorem switchWindows_disjoint (x s₀ : ℝ) (hl : l ∈ Set.Ioc (0 : ℝ) 1) :
    Set.PairwiseDisjoint (switchPairs s x s₀ : Set (ℝ × ℝ))
      (fun p => switchWindow s m x θ p l) := by
  intro p hp q hq hne
  refine Set.disjoint_left.mpr fun v hv hv' => hne ?_
  rcases le_total (p.1 - p.2) (q.1 - q.2) with h | h
  · exact switchWindow_order hm hθ hp hq hl hv hv' h
  · exact (switchWindow_order hm hθ hq hp hl hv' hv h).symm

/-- Mass strictly between the two simultaneous entries, including the center. -/
@[expose] noncomputable def switchMass (s : Finset ℝ) (m : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ z ∈ s with p.2 < z ∧ z < p.1, m z

/-- The area integral for one pair in `massrect`. -/
@[expose] noncomputable def switchRectangle (s : Finset ℝ) (m g : ℝ → ℝ)
    (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ a in Set.Ioc 0 (m p.1), ∫ b in Set.Ioc 0 (m p.2),
    g (-log ((switchMass s m p + a + b) * (p.1 - p.2) ^ θ)) /
      (switchMass s m p + a + b) ^ 2

include hm hx in
theorem switchRectangle_formula (θ : ℝ) (hp : p ∈ switchPairs s x T) (hg : Integrable g) :
    let F := fun l => ∫ v in switchWindow s m x θ p l, g v
    IntegrableOn F (Set.Ioc 0 1) ∧
      switchRectangle s m g θ p = ∫ l in Set.Ioc 0 1, F l := by
  obtain ⟨hp', hpa, hpb, _⟩ := mem_filter.mp hp
  obtain ⟨hpa', hpb'⟩ := mem_product.mp hp'
  have he : switchMass s m p = plusStart s m x p.1 + minusStart s m x p.2 :=
    (switch_mass m hx hpa hpb).symm
  unfold switchRectangle
  rw [he]
  exact mass_rectangle_ray_formula hg (rpow_pos_of_pos (sub_pos.mpr (hpb.trans hpa)) θ)
    (plusStart_pos hm hx p.1) (minusStart_pos hm hx p.2) (hm p.1 hpa').le (hm p.2 hpb').le

include hm hx hθ in
/-- Formula `massrect` over the actual pairs with interior exchange before
the cutoff. The constant is one for every nonnegative integrable kernel. -/
theorem sum_switchRectangle_le (T : ℝ) (hg : Integrable g) (hg₀ : ∀ v, 0 ≤ g v) :
    (∑ p ∈ switchPairs s x T, switchRectangle s m g θ p) ≤ ∫ v, g v := by
  let A := switchPairs s x T
  let F := fun p l => ∫ v in switchWindow s m x θ p l, g v
  have hi : ∀ p ∈ A, IntegrableOn (F p) (Set.Ioc 0 1) :=
    fun p hp => (switchRectangle_formula hm hx θ hp hg).1
  have h (l : ℝ) (hl : l ∈ Set.Ioc (0 : ℝ) 1) :
      ∑ p ∈ A, F p l ≤ ∫ v, g v := by
    unfold F
    rw [← integral_biUnion_finset A (s := fun p => switchWindow s m x θ p l)
      (fun p _ => measurableSet_switchWindow _ _ _ _ _ _)
      (switchWindows_disjoint hm hθ x T hl) (fun _ _ => hg.integrableOn)]
    exact setIntegral_le_integral hg (Filter.Eventually.of_forall hg₀)
  calc
    _ = ∑ p ∈ A, ∫ l in Set.Ioc 0 1, F p l :=
      sum_congr rfl fun p hp => (switchRectangle_formula hm hx θ hp hg).2
    _ = ∫ l in Set.Ioc 0 1, ∑ p ∈ A, F p l := (integral_finsetSum A hi).symm
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, ∫ v, g v :=
      integral_mono_ae (integrable_finsetSum A hi) (integrableOn_const (by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        ((ae_restrict_mem measurableSet_Ioc).mono h)
    _ = _ := by
      rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul]

end RemovableSingularityLean.OrderedLine
