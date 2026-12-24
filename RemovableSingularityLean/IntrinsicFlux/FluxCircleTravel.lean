/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleReach
import RemovableSingularityLean.IntrinsicFlux.FluxArcDistance
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# A continuous path through matched level arcs

§5. Append the last arc to a parametrized walk.
At the joining time use the terminal point of the preceding arc,
so every intermediate position is also reached by a closed prefix.
The distance estimate extends across the join by the triangle inequality.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set
local notation "Q" => ℝ × ℝ

private theorem flux_circle_travel_aux {ι : Type} {L : ι → ℝ → ℝ} {g : ι → Q → E3}
    {B : Set ℝ} {t r x y : ℝ} {p : List ι} {i j : ι}
    (hd : ∀ i u v, 0 ≤ u → u ≤ v → v ≤ L i r → dist (g i (r,u)) (g i (r,v)) ≤ v-u)
    (hr : r ∈ B) (ht : 0 ≤ t) (hi : p.head? = some i) (hj : p.getLast? = some j)
    (hc : p.IsChain (FluxArcNext L g r)) (hl : ∀ k ∈ p, 0 < L k r)
    (hx : x ∈ Ioo 0 (L i r)) (hy : y ∈ Ioc 0 (L j r))
    (he : x+t = ((p.map fun k => L k r).sum - L j r) + y) :
    ∃ γ : ℝ → E3, γ 0 = g i (r,x) ∧ γ t = g j (r,y) ∧
      (∀ u v, 0 ≤ u → u ≤ v → v ≤ t → dist (γ u) (γ v) ≤ v-u) ∧
      ∀ u ∈ Icc 0 t, FluxCircleReach L g B u (g i (r,x)) (γ u) := by
  induction p using List.reverseRecOn generalizing t j y with
  | nil => simp at hi
  | append_singleton q j' ih =>
    have hj' : j' = j := by simpa using hj
    subst j'
    have hsum : x+t = (q.map fun k => L k r).sum + y := by simpa using he
    by_cases hq : q = []
    · subst q
      have hji : j = i := by simpa using hi
      subst j
      simp only [List.map_nil,List.sum_nil,zero_add] at hsum
      refine ⟨fun u => g i (r,x+u),by simp,by simp only [hsum],?_,?_⟩
      · intro u v hu huv hv
        have h := hd i (x+u) (x+v) (add_nonneg hx.1.le hu) (by linarith only [huv])
          (by linarith only [hv,hsum,hy.2])
        simpa only [add_sub_add_left_eq_sub] using h
      intro u hu
      refine ⟨hu.1,r,hr,[i],i,i,x,x+u,rfl,rfl,hc,hl,hx,⟨add_pos_of_pos_of_nonneg hx.1 hu.1,
        by linarith only [hu.2,hsum,hy.2]⟩,by simp,rfl,rfl⟩
    let k := q.getLast hq
    have hk : q.getLast? = some k := List.getLast?_eq_some_getLast hq
    have hki : q.head? = some i := by rwa [List.head?_append_of_ne_nil _ hq] at hi
    have hpos : ∀ m ∈ q, 0 < L m r := fun m hm => hl m (List.mem_append_left _ hm)
    have hlen : L i r ≤ (q.map fun m => L m r).sum := by
      refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨i,List.mem_of_head? hki,rfl⟩)
      intro z hz
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hz
      exact (hpos m hm).le
    let a := t-y
    have ha : 0 ≤ a := by unfold a; linarith only [hsum,hlen,hx.2]
    have hat : a < t := sub_lt_self _ hy.1
    obtain ⟨β,hβ₀,hβa,hβ,hreach⟩ := ih ha hki hk hc.left_of_append hpos
      (show L k r ∈ Ioc 0 (L k r) from ⟨hpos k (List.mem_of_getLast? hk),le_rfl⟩)
      (by unfold a; linarith only [hsum])
    have hjoin : FluxArcNext L g r k j := (List.isChain_append.mp hc).2.2 k hk j rfl
    rw [hjoin.2.2] at hβa
    let γ := fun u => if u ≤ a then β u else g j (r,u-a)
    have hleft (u) (h : u ≤ a) : γ u = β u := ite_eq_left h
    have hright (u) (h : a < u) : γ u = g j (r,u-a) := ite_eq_right h.not_ge
    have hbound (v) (h : v ≤ t) : v-a ≤ L j r := by
      unfold a
      linarith only [h,hy.2]
    refine ⟨γ,(hleft _ ha).trans hβ₀,?_,?_,?_⟩
    · rw [hright _ hat,show t-a = y from sub_sub_cancel _ _]
    · intro u v hu huv hv
      rcases le_or_gt v a with hva|hav
      · rw [hleft _ (huv.trans hva),hleft _ hva]
        exact hβ u v hu huv hva
      rw [hright _ hav]
      rcases le_or_gt u a with hua|hau
      · rw [hleft _ hua]
        refine (dist_triangle _ (β a) _).trans ?_
        have h := hd j 0 (v-a) le_rfl (sub_nonneg.mpr hav.le) (hbound v hv)
        rw [← hβa] at h
        linarith only [h,hβ u a hu hua le_rfl]
      rw [hright _ hau]
      have h := hd j (u-a) (v-a) (sub_nonneg.mpr hau.le) (sub_le_sub_right huv a) (hbound v hv)
      simpa only [sub_sub_sub_cancel_right] using h
    intro u hu
    rcases le_or_gt u a with hua|hau
    · rw [hleft _ hua]
      exact hreach u ⟨hu.1,hua⟩
    rw [hright _ hau]
    refine ⟨hu.1,r,hr,q ++ [j],i,j,x,u-a,hi,hj,hc,hl,hx,
      ⟨sub_pos.mpr hau,hbound u hu.2⟩,?_,rfl,rfl⟩
    unfold a
    rw [List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton,add_sub_cancel_right]
    linarith only [hsum]

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    {B : Set ℝ} {t : ℝ} {x y : E3}

theorem flux_circle_reach_travel (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hxy : FluxCircleReach L g B t x y) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ γ t = y ∧ LipschitzOnWith 1 γ (Icc 0 t) ∧
      ∀ u ∈ Icc 0 t, FluxCircleReach L g B u x (γ u) := by
  obtain ⟨ht,r,hr,p,i,j,u,v,hi,hj,hc,hl,hu,hv,he,rfl,rfl⟩ := hxy
  obtain ⟨γ,h₀,h₁,hd,hreach⟩ := flux_circle_travel_aux (flux_arc_distance ha r) hr ht
    hi hj hc hl hu hv he
  refine ⟨γ,h₀,h₁,lipschitzOnWith_iff_dist_le_mul.mpr ?_,hreach⟩
  intro a ha b hb
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total a b with hab|hba
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hd a b ha.1 hab hb.2
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr hba)]
  exact hd b a hb.1 hba ha.2

theorem flux_circle_travel (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (hxy : FluxShiftRel L g B t x y) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ γ t = y ∧ LipschitzOnWith 1 γ (Icc 0 t) ∧
      ∀ u ∈ Icc 0 t, FluxCircleReach L g B u x (γ u) := by
  obtain ⟨ht,r,hr,p,i,j,u,v,⟨hi,hj,hc,hl,hu,hv,he⟩,hx,hy⟩ := hxy
  exact flux_circle_reach_travel ha
    ⟨ht,r,hr,p,i,j,u,v,hi,hj,hc,hl,hu,Ioo_subset_Ioc_self hv,he,hx,hy⟩

end RemovableSingularityLean.IntrinsicFlux
