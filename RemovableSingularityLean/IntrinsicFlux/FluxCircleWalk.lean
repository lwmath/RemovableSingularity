/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWalkSubstitution
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.IntrinsicFlux.FluxHitIncrement
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparison with a moving circle along a walk

§5. The predicted position uses the remaining
time as its last argument. Propagate its error along each
piece and charge the jumps to distinct prefixes of the walk.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal
local notation "E" => ENNReal.ofReal

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}
    {f : ι → ℝ → ℝ → E3} {T : ℝ} {W : ι → ℝ≥0∞} {w : ι → ℝ → ℝ≥0∞} {H : ℝ → ℝ≥0∞}
    {t x y : ℝ} {i j : ι} {p : List ι}

private theorem flux_circle_last (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j → ∀ τ,
      E ‖f j v (τ-v) - f j u (τ-u)‖ ≤ ∫⁻ z in Ioc u v, w j z)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p i j x y → w j y ≤ H t)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hl : ∀ k ∈ p, 0 < L k) (hx : x ∈ Ioo 0 (L i))
    {a b u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (huy : u ≤ y) (hy : y ≤ L j)
    (he : x + a = ((p.map L).sum - L j) + u) (hb : b = a-u+y) :
    E ‖f j y (T-b) - f j u (T-a)‖ ≤ ∫⁻ z in Ioc a b, H z := by
  have h := hf j (hl j (List.mem_of_getLast? hj)) u y hu huy hy (T-a+u)
  rw [show T-a+u-y = T-b by linarith only [hb],add_sub_cancel_right] at h
  refine h.trans ?_
  rw [flux_walk_translate _ u y (a-u),sub_add_cancel,← hb,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
  exact hH z (ha.trans hz.1.le) p j _ ⟨hi,hj,hc,hl,hx,
    ⟨by linarith only [hu,hz.1],by linarith only [hz.2,hy,hb]⟩,by linarith only [he]⟩

theorem flux_circle_walk (hf : ∀ j, 0 < L j → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L j → ∀ τ,
      E ‖f j v (τ-v) - f j u (τ-u)‖ ≤ ∫⁻ z in Ioc u v, w j z)
    (hH : ∀ t, 0 ≤ t → ∀ p j y, FluxShiftWalk L R t p i j x y → w j y ≤ H t)
    (hjoin : ∀ k j, R k j → ∀ τ, E ‖f j 0 τ - f k (L k) τ‖ ≤ W k) (ht : 0 ≤ t)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hl : ∀ k ∈ p, 0 < L k) (hx : x ∈ Ioo 0 (L i)) (hy : y ∈ Ioc 0 (L j))
    (he : x+t = ((p.map L).sum - L j) + y) :
    E ‖f j y (T-t) - f i x T‖ ≤ (∫⁻ z in Ioc 0 t, H z) + fluxShiftCost L R t W i x := by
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
      have hb := flux_circle_last (T := T) hf hH hi hj hc hl hx (a := 0) (b := t) le_rfl hx.1.le
        (by linarith only [ht,hsum]) hy.2 (by simp) (by linarith only [hsum])
      rw [sub_zero] at hb
      exact hb.trans (le_add_of_nonneg_right zero_le)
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
    have h₂ := flux_circle_last (T := T) hf hH hi hj hc hl hx h₀ (u := 0) le_rfl hy.1.le hy.2
      (by rw [List.map_append,List.sum_append]; simp; linarith only [hsum]) (b := t) (by ring)
    have hjk : R k j := (List.isChain_append.mp hc).2.2 k hk j rfl
    have hhit : FluxShiftHit L R t q i k x :=
      ⟨hki,hk,hc.left_of_append,hpos,hx,by constructor <;> linarith only [hsum,hlen,hx.2,hy.1]⟩
    have hcost := flux_hit_increment hhit W
    rw [show (q.map L).sum - x = t-y by linarith only [hsum]] at hcost
    have h₃ := hjoin k j hjk (T-(t-y))
    have hdis : Disjoint (Ioc 0 (t-y)) (Ioc (t-y) t) :=
      disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv.1
    have htri (a b c : E3) : E ‖a-c‖ ≤ E ‖a-b‖ + E ‖b-c‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (dist_triangle a b c)
    refine (htri _ (f j 0 (T-(t-y))) _).trans (add_le_add h₂
      ((htri _ (f k (L k) (T-(t-y))) _).trans (add_le_add h₃ h₁)) |>.trans ?_)
    rw [← Ioc_union_Ioc_eq_Ioc h₀ (sub_le_self t hy.1.le),lintegral_union measurableSet_Ioc hdis]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl hcost)
    ac_rfl

end RemovableSingularityLean.IntrinsicFlux
