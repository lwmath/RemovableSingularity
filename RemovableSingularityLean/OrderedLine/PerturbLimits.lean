/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbRectangles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# One-sided limits of an entering atom

At a fixed bias, the order between each pair with distinct entry
times is locally constant. For a tied pair, approaching from the side
where the given atom enters earlier removes its partner from the
preceding set. Approaching from the other side inserts the partner.
-/

public section

open Finset MeasureTheory Real Filter Topology

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y z a b θ T : ℝ} {u : Bias}

theorem continuous_entryTime (x y : ℝ) : Continuous (entryTime x y) := by
  by_cases h : x < y
  · simp only [show entryTime x y = fun u : Bias => (y - x) / (1 - (u : ℝ)) by
      ext u; rw [entryTime, ite_eq_left h]]
    exact continuous_const.div (continuous_const.sub continuous_subtype_val)
      (fun u => (sub_pos.mpr (bias_lt_one u)).ne')
  · simp only [show entryTime x y = fun u : Bias => (x - y) / (u : ℝ) by
      ext u; rw [entryTime, ite_eq_right h]]
    exact continuous_const.div continuous_subtype_val (fun u => (bias_pos u).ne')

theorem strictMono_entryTime (ha : x < a) : StrictMono (entryTime x a) := by
  intro u v huv
  rw [entryTime, entryTime, ite_eq_left ha, ite_eq_left ha]
  exact div_lt_div_of_pos_left (sub_pos.mpr ha) (sub_pos.mpr (bias_lt_one v))
    (sub_lt_sub_left (show (u : ℝ) < v from huv) _)

theorem strictAnti_entryTime (hb : b < x) : StrictAnti (entryTime x b) := by
  intro u v huv
  rw [entryTime, entryTime, ite_eq_right hb.not_gt, ite_eq_right hb.not_gt]
  exact div_lt_div_of_pos_left (sub_pos.mpr hb) (bias_pos u) huv

private theorem entryTime_right_mul (ha : x < a) (u : Bias) :
    (1 - (u : ℝ)) * entryTime x a u = a - x := by
  rw [entryTime, ite_eq_left ha, mul_div_cancel₀ _ (sub_pos.mpr (bias_lt_one u)).ne']

private theorem entryTime_left_mul (hb : b ≤ x) (u : Bias) :
    (u : ℝ) * entryTime x b u = x - b := by
  rw [entryTime, ite_eq_right hb.not_gt, mul_div_cancel₀ _ (bias_pos u).ne']

/-- The order on either side of an exact tie is determined by the
entry time of the observed atom alone. -/
theorem tied_entry_order (hy : y ≠ x) (hz : z ≠ y)
    (ht : entryTime x z u = entryTime x y u) (v : Bias) :
    entryTime x z v < entryTime x y v ↔ entryTime x y u < entryTime x y v := by
  rw [entryTime_lt_iff _ _ _ (entryTime_pos hy v)]
  rcases hy.lt_or_gt with h | h <;> rcases le_or_gt z x with h' | h'
  · have hh := entryTime_left_mul h' u
    rw [ht, entryTime_left_mul h.le u] at hh
    exact (hz (by linarith only [hh])).elim
  · have hh := entryTime_right_mul h' u
    rw [ht] at hh
    have hu := entryTime_left_mul h.le u
    have hv := entryTime_left_mul h.le v
    constructor
    · intro he
      linarith only [hh, hu, hv, he.2]
    · intro he
      exact ⟨by linarith only [hv, h, h'], by linarith only [hh, hu, hv, he]⟩
  · have hh := entryTime_left_mul h' u
    rw [ht] at hh
    have hu := entryTime_right_mul h u
    have hv := entryTime_right_mul h v
    constructor
    · intro he
      linarith only [hh, hu, hv, he.1]
    · intro he
      exact ⟨by linarith only [hh, hu, hv, he], by linarith only [hv, h, h']⟩
  · have hh := entryTime_right_mul h' u
    rw [ht, entryTime_right_mul h u] at hh
    exact (hz (by linarith only [hh])).elim

private theorem eventually_order (x y z : ℝ) (u : Bias)
    (hn : entryTime x z u ≠ entryTime x y u) :
    ∀ᶠ v in 𝓝 u, entryTime x z v < entryTime x y v ↔ entryTime x z u < entryTime x y u := by
  have ha := (continuous_entryTime x y).tendsto u
  have hb := (continuous_entryTime x z).tendsto u
  rcases hn.lt_or_gt with h | h
  · exact (hb.eventually_lt ha h).mono fun v hv => iff_of_true hv h
  · exact (ha.eventually_lt hb h).mono fun v hv => iff_of_false hv.not_gt h.not_gt

theorem preceding_eventually_earlier (s : Finset ℝ) (hy : y ≠ x) (u : Bias) :
    ∀ᶠ v in 𝓝 u, entryTime x y v < entryTime x y u →
      preceding s x y v = preceding s x y u := by
  have hh : ∀ᶠ v in 𝓝 u, ∀ z ∈ s, entryTime x y v < entryTime x y u →
      (entryTime x z v < entryTime x y v ↔ entryTime x z u < entryTime x y u) := by
    refine (eventually_all_finset s).mpr fun z _ => ?_
    by_cases hz : z = y
    · subst z
      exact Eventually.of_forall fun _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
    by_cases he : entryTime x z u = entryTime x y u
    · exact Eventually.of_forall fun v h => iff_of_false
        (fun h' => h.not_gt ((tied_entry_order hy hz he v).mp h')) he.not_lt
    exact (eventually_order _ _ _ _ he).mono fun _ h _ => h
  exact hh.mono fun _ hv h => filter_congr fun z hz => hv z hz h

/-- The order on the side where `y` is delayed includes all its ties
other than `y` itself. -/
theorem preceding_eventually_later (s : Finset ℝ) (hy : y ≠ x) (u : Bias) :
    ∀ᶠ v in 𝓝 u, entryTime x y u < entryTime x y v →
      preceding s x y v = s.filter (fun z => z ≠ y ∧ entryTime x z u ≤ entryTime x y u) := by
  have hh : ∀ᶠ v in 𝓝 u, ∀ z ∈ s, entryTime x y u < entryTime x y v →
      (entryTime x z v < entryTime x y v ↔ z ≠ y ∧ entryTime x z u ≤ entryTime x y u) := by
    refine (eventually_all_finset s).mpr fun z _ => ?_
    by_cases hz : z = y
    · subst z
      exact Eventually.of_forall fun _ _ => iff_of_false (lt_irrefl _) (fun h => h.1 rfl)
    by_cases he : entryTime x z u = entryTime x y u
    · exact Eventually.of_forall fun v h => iff_of_true
        ((tied_entry_order hy hz he v).mpr h) ⟨hz, he.le⟩
    exact (eventually_order _ _ _ _ he).mono fun _ h _ =>
      h.trans ⟨fun h => ⟨hz, h.le⟩, fun h => h.2.lt_of_ne he⟩
  exact hh.mono fun _ hv h => filter_congr fun z hz => hv z hz h

private theorem delayed_switch (ha : x < a) (hb : b < x) (has : a ∈ s) (hbs : b ∈ s)
    (hu : (u : ℝ) = (x - b) / (a - b)) :
    s.filter (fun z => z ≠ a ∧ entryTime x z u ≤ entryTime x a u) =
      insert b (s.filter (fun z => b < z ∧ z < a)) ∧
    s.filter (fun z => z ≠ b ∧ entryTime x z u ≤ entryTime x b u) =
      insert a (s.filter (fun z => b < z ∧ z < a)) := by
  have ht := sub_pos.mpr (hb.trans ha)
  have he := (eq_div_iff ht.ne').mp hu
  obtain ⟨hp, hn⟩ := entryTime_switch ha hb hu
  have he' : x + (1 - (u : ℝ)) * (a - b) = a := by linarith only [he]
  simp only [hp, hn, entryTime_le_iff _ _ _ ht.le, he, he', sub_sub_cancel]
  constructor
  · ext z
    simp only [mem_insert, mem_filter]
    constructor
    · rintro ⟨hz, hn, hbz, hza⟩
      rcases hbz.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr ⟨hz, h, hza.lt_of_ne hn⟩
    · rintro (rfl | ⟨hz, hbz, hza⟩)
      · exact ⟨hbs, (hb.trans ha).ne, le_rfl, (hb.trans ha).le⟩
      · exact ⟨hz, hza.ne, hbz.le, hza.le⟩
  · ext z
    simp only [mem_insert, mem_filter]
    constructor
    · rintro ⟨hz, hn, hbz, hza⟩
      rcases hza.eq_or_lt with h | h
      · exact .inl h
      · exact .inr ⟨hz, hbz.lt_of_ne (Ne.symm hn), h⟩
    · rintro (rfl | ⟨hz, hbz, hza⟩)
      · exact ⟨has, (hb.trans ha).ne', (hb.trans ha).le, le_rfl⟩
      · exact ⟨hz, hbz.ne', hbz.le, hza.le⟩

theorem continuous_cumulative (hi : Integrable k) : Continuous (cumulative k) := by
  have he {p q : ℝ} (h : p ≤ q) :
      cumulative k q = cumulative k p + ∫ t in p..q, k t := by
    rw [intervalIntegral.integral_of_le h, cumulative, ← Set.Iic_union_Ioc_eq_Iic h,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn
        hi.integrableOn, cumulative]
  have h : cumulative k = fun q => cumulative k 0 + ∫ t in (0 : ℝ)..q, k t := by
    ext q
    rcases le_total 0 q with h | h
    · exact he h
    · rw [he h, intervalIntegral.integral_symm, add_assoc, neg_add_cancel, add_zero]
  rw [h]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hi.intervalIntegrable) 0)

/-- The single summand in the finite cutoff drop sum, including
the indicator of strict entry before `T`. -/
@[expose] noncomputable def entryDrop (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ T x y : ℝ) (u : Bias) : ℝ :=
  if entryTime x y u < T then
    ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q
  else 0

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hk : Continuous k) (hi : Integrable k)

include hm hx hk hi in
theorem tendsto_entryDrop {l : Filter Bias} (hl : l ≤ 𝓝 u)
    (hy : y ∈ s) (hne : y ≠ x) (θ : ℝ) (ht : ∀ᶠ v in l, entryTime x y v < T)
    {σ : ℝ} (hσ : 0 < σ) (hpre : ∀ᶠ v in l, entryMass s m x y v 0 = σ) :
    Tendsto (entryDrop s m k θ T x y) l (𝓝 (massDrop k (entryTime x y u ^ θ) σ (m y))) := by
  have hd := rpow_pos_of_pos (entryTime_pos hne u) θ
  have hd' := (((continuous_entryTime x y).tendsto u).mono_left hl).rpow_const
    (p := θ) (Or.inl (entryTime_pos hne u).ne')
  have hf (r : ℝ) (hr : 0 < r) :
      Tendsto (fun v => cumulative k (-log (r * entryTime x y v ^ θ))) l
        (𝓝 (cumulative k (-log (r * entryTime x y u ^ θ)))) :=
    ((continuous_cumulative hi).tendsto _).comp
      (((tendsto_const_nhds.mul hd').log (mul_pos hr hd).ne').neg)
  refine ((hf σ hσ).sub (hf _ (add_pos hσ (hm y hy)))).congr' ?_
  filter_upwards [ht, hpre] with v hv hp
  rw [entryDrop, ite_eq_left hv, integral_entryDensity_eq_massDrop hm hx hy hne hk hi, hp]
  rfl

include hm hx hk hi in
theorem tendsto_entryDrop_earlier {l : Filter Bias} (hl : l ≤ 𝓝 u)
    (hy : y ∈ s) (hne : y ≠ x) (θ : ℝ) (ht : entryTime x y u ≤ T)
    (he : ∀ᶠ v in l, entryTime x y v < entryTime x y u) :
    Tendsto (entryDrop s m k θ T x y) l
      (𝓝 (massDrop k (entryTime x y u ^ θ) (entryMass s m x y u 0) (m y))) := by
  refine tendsto_entryDrop hm hx hk hi hl hy hne θ (he.mono fun _ h => h.trans_le ht)
    (entryMass_pos hm hx hne u le_rfl) ?_
  filter_upwards [he, (preceding_eventually_earlier s hne u).filter_mono hl] with v hv h
  rw [entryMass, entryMass, h hv]

include hm hx hk hi in
private theorem tendsto_entryDrop_later {l : Filter Bias} (hl : l ≤ 𝓝 u)
    (hy : y ∈ s) (hne : y ≠ x) (θ : ℝ) (ht : entryTime x y u < T)
    (he : ∀ᶠ v in l, entryTime x y u < entryTime x y v)
    {σ : ℝ} (hσ : 0 < σ)
    (hs : (∑ z ∈ s with z ≠ y ∧ entryTime x z u ≤ entryTime x y u, m z) = σ) :
    Tendsto (entryDrop s m k θ T x y) l
      (𝓝 (massDrop k (entryTime x y u ^ θ) σ (m y))) := by
  have hh := ((continuous_entryTime x y).tendsto u).eventually_lt tendsto_const_nhds ht
  refine tendsto_entryDrop hm hx hk hi hl hy hne θ (hh.filter_mono hl) hσ ?_
  filter_upwards [he, (preceding_eventually_later s hne u).filter_mono hl] with v hv h
  rw [entryMass, h hv, add_zero, hs]

include hm hx hi in
/-- Actual left and right limits at a pre-cutoff switch. The right
atom has the signed mixed difference as jump, the left atom its negative. -/
theorem tendsto_entryDrop_switch (hd : ContDiff ℝ 1 k) (θ : ℝ)
    (ha : x < a) (hb : b < x) (has : a ∈ s) (hbs : b ∈ s)
    (hu : (u : ℝ) = (x - b) / (a - b)) (ht : a - b < T) :
    let d := (a - b) ^ θ
    let σ := switchMass s m (a, b)
    let R := switchRectangle s m (fun v => k v + deriv k v) θ (a, b)
    Tendsto (entryDrop s m k θ T x a) (𝓝[<] u) (𝓝 (massDrop k d σ (m a))) ∧
    Tendsto (entryDrop s m k θ T x a) (𝓝[>] u) (𝓝 (massDrop k d (σ + m b) (m a))) ∧
    Tendsto (entryDrop s m k θ T x b) (𝓝[<] u) (𝓝 (massDrop k d (σ + m a) (m b))) ∧
    Tendsto (entryDrop s m k θ T x b) (𝓝[>] u) (𝓝 (massDrop k d σ (m b))) ∧
    massDrop k d σ (m a) - massDrop k d (σ + m b) (m a) = R ∧
    massDrop k d (σ + m a) (m b) - massDrop k d σ (m b) = -R := by
  intro d σ R
  obtain ⟨ta, tb⟩ := entryTime_switch ha hb hu
  obtain ⟨pa, pb⟩ := preceding_switch s ha hb hu
  obtain ⟨la, lb⟩ := delayed_switch ha hb has hbs hu
  have hp : 0 < σ := by
    change 0 < ∑ z ∈ s with b < z ∧ z < a, m z
    rw [← switch_mass m hx ha hb]
    exact add_pos (plusStart_pos hm hx _) (minusStart_pos hm hx _)
  have hlo : ∀ᶠ v in 𝓝[<] u, v < u := self_mem_nhdsWithin
  have hhi : ∀ᶠ v in 𝓝[>] u, u < v := self_mem_nhdsWithin
  have hR : massDrop k d σ (m a) - massDrop k d (σ + m b) (m a) = R :=
    massDrop_mixed hd hi hp (rpow_pos_of_pos (sub_pos.mpr (hb.trans ha)) θ)
      (hm a has).le (hm b hbs).le
  refine ⟨?_, ?_, ?_, ?_, hR, ?_⟩
  · have h := tendsto_entryDrop_earlier hm hx hd.continuous hi nhdsWithin_le_nhds has ha.ne'
      θ (ta.le.trans ht.le) (hlo.mono fun _ h => strictMono_entryTime ha h)
    rw [ta, entryMass, pa, add_zero] at h
    exact h
  · have h := tendsto_entryDrop_later hm hx hd.continuous hi nhdsWithin_le_nhds has ha.ne'
      θ (ta.trans_lt ht) (hhi.mono fun _ h => strictMono_entryTime ha h)
      (add_pos hp (hm b hbs)) (by
        rw [la, sum_insert (show b ∉ s.filter (fun z => b < z ∧ z < a) from fun h =>
          (mem_filter.mp h).2.1.false), add_comm]
        rfl)
    rw [ta] at h
    exact h
  · have h := tendsto_entryDrop_later hm hx hd.continuous hi nhdsWithin_le_nhds hbs hb.ne
      θ (tb.trans_lt ht) (hlo.mono fun _ h => strictAnti_entryTime hb h)
      (add_pos hp (hm a has)) (by
        rw [lb, sum_insert (show a ∉ s.filter (fun z => b < z ∧ z < a) from fun h =>
          (mem_filter.mp h).2.2.false), add_comm]
        rfl)
    rw [tb] at h
    exact h
  · have h := tendsto_entryDrop_earlier hm hx hd.continuous hi nhdsWithin_le_nhds hbs hb.ne
      θ (tb.le.trans ht.le) (hhi.mono fun _ h => strictAnti_entryTime hb h)
    rw [tb, entryMass, pb, add_zero] at h
    exact h
  · rw [← hR, massDrop_switch, neg_sub]

end RemovableSingularityLean.OrderedLine
