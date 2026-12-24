/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWalkSubstitution
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Variation along an arclength walk

§5. Apply the estimate on each closed piece and
ignore the finitely many end times in the integrals. The walk
can revisit an arc. Only consecutive values need agree.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal
local notation "E" => ENNReal.ofReal

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}
    {f : ι → ℝ → ℝ} {w : ι → ℝ → ℝ≥0∞} {H : ℝ → ℝ≥0∞}
    {t x y : ℝ} {i j : ι} {p : List ι}

private theorem flux_walk_last (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j →
      E |f j v - f j u| ≤ ∫⁻ z in Ioc u v, w j z)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p i j x y → w j y ≤ H t)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hl : ∀ k ∈ p, 0 < L k) (hx : x ∈ Ioo 0 (L i))
    {a b u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (huy : u ≤ y) (hy : y ≤ L j)
    (he : x + a = ((p.map L).sum - L j) + u) (hb : b = a-u+y) :
    E |f j y - f j u| ≤ ∫⁻ z in Ioc a b, H z := by
  refine (hf j (hl j (List.mem_of_getLast? hj)) u y hu huy hy).trans ?_
  rw [flux_walk_translate _ u y (a-u),sub_add_cancel,← hb,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
  exact hH z (ha.trans hz.1.le) p j _ ⟨hi,hj,hc,hl,hx,
    ⟨by linarith only [hu,hz.1],by linarith only [hz.2,hy,hb]⟩,by linarith only [he]⟩

theorem flux_walk_variation (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j →
      E |f j v - f j u| ≤ ∫⁻ z in Ioc u v, w j z)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p i j x y → w j y ≤ H t)
    (hjoin : ∀ k j, R k j → f k (L k) = f j 0) (ht : 0 ≤ t)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hl : ∀ k ∈ p, 0 < L k) (hx : x ∈ Ioo 0 (L i)) (hy : y ∈ Ioc 0 (L j))
    (he : x+t = ((p.map L).sum - L j) + y) :
    E |f j y - f i x| ≤ ∫⁻ z in Ioc 0 t, H z := by
  induction p using List.reverseRecOn generalizing t j y with
  | nil => simp at hi
  | append_singleton q j' ih =>
    have hj' : j' = j := by simpa using hj
    subst j'
    have hsum : x+t = (q.map L).sum + y := by simpa using he
    by_cases hq : q = []
    · subst q
      have hji : j = i := by simpa using hi
      subst j
      simp only [List.map_nil,List.sum_nil,zero_add] at hsum
      exact flux_walk_last hf hH hi hj hc hl hx le_rfl hx.1.le
        (by linarith only [ht,hsum]) hy.2 (by simp) (by linarith only [hsum])
    let k := q.getLast hq
    have hk : q.getLast? = some k := List.getLast?_eq_some_getLast hq
    have hki : q.head? = some i := by
      cases q with
      | nil => exact (hq rfl).elim
      | cons => exact hi
    have hpos : ∀ m ∈ q, 0 < L m := fun m hm => hl m (List.mem_append_left _ hm)
    have hlen : L i ≤ (q.map L).sum := by
      refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨i,List.mem_of_head? hki,rfl⟩)
      intro z hz
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hz
      exact (hpos m hm).le
    have h₀ : 0 ≤ t-y := by linarith only [hsum,hlen,hx.2]
    have h₁ := ih h₀ hki hk hc.left_of_append hpos
      (show L k ∈ Ioc 0 (L k) from ⟨hpos k (List.mem_of_getLast? hk),le_rfl⟩)
      (by linarith only [hsum])
    have h₂ := flux_walk_last hf hH hi hj hc hl hx h₀ (u := 0) le_rfl hy.1.le hy.2
      (by rw [List.map_append,List.sum_append]; simp; linarith only [hsum]) (b := t) (by ring)
    have hjk : R k j := (List.isChain_append.mp hc).2.2 k hk j rfl
    rw [hjoin k j hjk] at h₁
    have hdis : Disjoint (Ioc 0 (t-y)) (Ioc (t-y) t) :=
      disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv.1
    rw [← Ioc_union_Ioc_eq_Ioc h₀ (sub_le_self t hy.1.le),lintegral_union measurableSet_Ioc hdis]
    refine (ENNReal.ofReal_le_ofReal (abs_sub_le (f j y) (f j 0) (f i x))).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),add_comm]
    exact add_le_add h₁ h₂

end RemovableSingularityLean.IntrinsicFlux
