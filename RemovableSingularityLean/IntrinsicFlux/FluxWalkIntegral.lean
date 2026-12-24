/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Vector increments along an arclength walk

§5. Translate the integral on each piece to the
displacement parameter. The velocity is prescribed only in the
interior of the piece, and matching endpoint values cancel when
the successive increments are added.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}
    {f w : ι → ℝ → E3} {H : ℝ → E3} {t x y : ℝ} {i j : ι} {p : List ι}

private theorem flux_walk_integral_last
    (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j →
      IntegrableOn (w j) (Ioc u v) ∧ (∫ z in Ioc u v, w j z) = f j v - f j u)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p i j x y → w j y = H t)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hl : ∀ k ∈ p, 0 < L k) (hx : x ∈ Ioo 0 (L i))
    {a b u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (huy : u ≤ y) (hy : y ≤ L j)
    (he : x + a = ((p.map L).sum - L j) + u) (hb : b = a-u+y) :
    IntegrableOn H (Ioc a b) ∧ (∫ z in Ioc a b, H z) = f j y - f j u := by
  obtain ⟨hw,hint⟩ := hf j (hl j (List.mem_of_getLast? hj)) u y hu huy hy
  have hemb := (MeasurableEquiv.subRight (a-u)).measurableEmbedding
  have hm := (measurePreserving_sub_right volume (a-u)).restrict_image_emb hemb (Ioc a b)
  rw [image_sub_const_Ioc,sub_sub_cancel,show b-(a-u) = y by rw [hb,add_sub_cancel_left]] at hm
  have hvel : w j ∘ (· - (a-u)) =ᵐ[volume.restrict (Ioc a b)] H := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    refine hH z (ha.trans hz.1.le) p j (z-(a-u)) ?_
    exact ⟨hi,hj,hc,hl,hx,⟨by linarith only [hu,hz.1],by linarith only [hz.2,hy,hb]⟩,
      by linarith only [he]⟩
  exact ⟨((hm.integrable_comp_emb hemb).mpr hw).congr hvel,
    (integral_congr_ae hvel.symm).trans ((hm.integral_comp hemb (w j)).trans hint)⟩

theorem flux_walk_integral
    (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j →
      IntegrableOn (w j) (Ioc u v) ∧ (∫ z in Ioc u v, w j z) = f j v - f j u)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p i j x y → w j y = H t)
    (hjoin : ∀ k j, R k j → f k (L k) = f j 0) (ht : 0 ≤ t)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hl : ∀ k ∈ p, 0 < L k) (hx : x ∈ Ioo 0 (L i)) (hy : y ∈ Ioc 0 (L j))
    (he : x+t = ((p.map L).sum - L j) + y) :
    IntegrableOn H (Ioc 0 t) ∧ (∫ z in Ioc 0 t, H z) = f j y - f i x := by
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
      exact flux_walk_integral_last hf hH hi hj hc hl hx le_rfl hx.1.le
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
    have h₂ := flux_walk_integral_last hf hH hi hj hc hl hx h₀ (u := 0) le_rfl hy.1.le hy.2
      (by rw [List.map_append,List.sum_append]; simp; linarith only [hsum])
      (b := t) (by rw [sub_zero,sub_add_cancel])
    have hjk : R k j := (List.isChain_append.mp hc).2.2 k hk j rfl
    have hdis : Disjoint (Ioc 0 (t-y)) (Ioc (t-y) t) :=
      disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv.1
    rw [← Ioc_union_Ioc_eq_Ioc h₀ (sub_le_self t hy.1.le)]
    refine ⟨h₁.1.union h₂.1,?_⟩
    rw [setIntegral_union hdis measurableSet_Ioc h₁.1 h₂.1,h₁.2,h₂.2,hjoin k j hjk,
      add_comm,sub_add_sub_cancel]

end RemovableSingularityLean.IntrinsicFlux
