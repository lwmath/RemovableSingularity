/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.Sliding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sliding through the entire range of the disk labels

§3. Start at the label of an arbitrary point
of the compact closure. At the last nonnegative contact the perturbation
excludes the puncture itself, since the current defining function has
a linear bound there. This gives bounds for every label on the closure.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

variable {V : Set E} {W : ℝ → E → ℝ} {u : E → ℝ} {a τ : ℝ}

private theorem last_nonnegative_contact {K : Set E} {F : ℝ × E → ℝ} {a : ℝ} {p : E}
    (hk : IsCompact K) (hp : p ∈ K) (ha : a ∈ J)
    (hc : ContinuousOn F (I ×ˢ K)) (hstart : 0 ≤ F (a, p)) (hend : ∀ x ∈ K, F (1, x) < 0) :
    ∃ t ∈ J, a ≤ t ∧ ∃ x ∈ K, F (t, x) = 0 ∧ IsMaxOn (fun y => F (t, y)) K x := by
  let A := F ⁻¹' Ici 0 ∩ (I ×ˢ K)
  have hc' : IsCompact A := by
    obtain ⟨C, hC, he⟩ := continuousOn_iff_isClosed.mp hc _ (isClosed_Ici (a := 0))
    unfold A
    rw [he]
    exact (isCompact_Icc.prod hk).inter_left hC
  have h₀ : (a, p) ∈ A := ⟨hstart, Ioo_subset_Icc_self ha, hp⟩
  obtain ⟨⟨t, x⟩, hx, ht⟩ := hc'.exists_isMaxOn ⟨_, h₀⟩ continuous_fst.continuousOn
  have h₁ : a ≤ t := ht h₀
  have hn : 0 ≤ F (t, x) := hx.1
  have h₂ : t < 1 := lt_of_le_of_ne hx.2.1.2 fun he => by
    rw [he] at hn
    exact (hend x hx.2.2).not_ge hn
  have ht' : t ∈ J := ⟨ha.1.trans_le h₁, h₂⟩
  have hle (y) (hy : y ∈ K) : F (t, y) ≤ 0 := by
    by_contra! h
    have hc'' : ContinuousOn (fun s => F (s, y)) I :=
      hc.comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
        (fun _ hs => ⟨hs, hy⟩)
    have hI : I ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
    have hpos := (hc''.continuousAt hI).eventually_const_lt h
    obtain ⟨s, hs, hs', hs''⟩ := (eventually_mem_nhdsWithin.and
      (show ∀ᶠ s in 𝓝[>] t, s ∈ I ∧ 0 < F (s, y) from
        ((eventually_mem_set.mpr hI).and hpos).filter_mono nhdsWithin_le_nhds)).exists
    exact (show t < s from hs).not_ge (ht (show (s, y) ∈ A from ⟨hs''.le, hs', hy⟩))
  have hz := le_antisymm (hle x hx.2.2) hn
  exact ⟨t, ht', h₁, x, hx.2.2, hz, fun y hy => (hle y hy).trans hz.ge⟩

private theorem positive_near_zero {D : E → ℝ} {ε : ℝ} (h₀ : (0 : E) ∈ closure V)
    (hv : ∀ y ∈ V, y ≠ 0) (hd : ContDiffAt ℝ 1 D 0) (hz : D 0 = 0)
    (hε : 0 < ε) (hτ : τ < 1) :
    ∃ x ∈ V, 0 < D x + ε * (‖x‖ / 2) ^ τ := by
  obtain ⟨L, T, ht, hL⟩ := hd.exists_lipschitzOnWith
  have ht' : (0 : E) ∈ closure (V ∩ T) := by
    refine mem_closure_iff_nhds.mpr fun U hu => ?_
    obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := mem_closure_iff_nhds.mp h₀ _ (inter_mem hu ht)
    exact ⟨x, hx, hx'', hx'⟩
  obtain ⟨x, hx, hpos⟩ := perturbed_positive_near_puncture (D := D) (L := 2 * L)
    (r := fun y => ‖y‖ / 2) ht' (continuousAt_id.norm.div_const 2)
    (by rw [norm_zero, zero_div])
    (fun y hy => half_pos (norm_pos_iff.mpr (hv y hy.1))) hτ hε (by
      intro y hy
      have h := hL.dist_le_mul y hy.2 0 (mem_of_mem_nhds ht)
      rw [Real.dist_eq, hz, sub_zero, dist_zero_right] at h
      linarith only [(abs_le.mp h).1])
  exact ⟨x, hx.1, hpos⟩

private theorem slide_upper_bound
    (hk : IsCompact (closure V)) (hv : ∀ y ∈ V, y ≠ 0)
    (hr : ∀ y ∈ closure V, ‖y‖ ≤ 2)
    (ha : 0 < a) (hτ : 0 < τ) (hτ' : τ < 1)
    (hc : ContinuousOn (fun q : ℝ × E => W q.1 q.2) (I ×ˢ closure V))
    (hd : ∀ t ∈ J, ContDiffAt ℝ 1 (W t) 0)
    (hm : ∀ x ∈ closure V, ∀ t ∈ J, deriv (fun s => W s x) t ≤ -a)
    (hu : ∀ x ∈ closure V, u x ∈ J ∧ W (u x) x = 0)
    (hend : ∀ x ∈ closure V, W 1 x < 0)
    (htest : ∀ t ∈ J, ∀ x ∈ V, ∀ ε : ℝ, 0 < ε → W t x + ε * (‖x‖ / 2) ^ τ = 0 →
      ¬IsMaxOn (fun y => W t y + ε * (‖y‖ / 2) ^ τ) (closure V) x)
    (p : E) (hp : p ∈ closure V) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x ∈ closure V \ V, x ≠ 0 ∧ u p - δ < u x := by
  have hc' : ContinuousOn (W 1) (closure V) :=
    hc.comp ((continuous_const (y := (1 : ℝ))).prodMk continuous_id).continuousOn
      (fun _ hx => ⟨⟨by norm_num, le_rfl⟩, hx⟩)
  obtain ⟨x₀, hx₀, hmax₀⟩ := hk.exists_isMaxOn ⟨p, hp⟩ hc'
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (neg_pos.mpr (hend x₀ hx₀)) (mul_pos ha hδ))
  let F : ℝ × E → ℝ := fun q => W q.1 q.2 + ε * (‖q.2‖ / 2) ^ τ
  have hF : ContinuousOn F (I ×ˢ closure V) :=
    hc.add (continuous_const.mul
      ((continuous_snd.norm.div_const 2).rpow_const (fun _ => .inr hτ.le))).continuousOn
  have hsmall (x) (hx : x ∈ closure V) : ε * (‖x‖ / 2) ^ τ ≤ ε :=
    mul_le_of_le_one_right hε.le
      (Real.rpow_le_one (by positivity) ((div_le_one two_pos).mpr (hr x hx)) hτ.le)
  have he (x) (hx : x ∈ closure V) : F (1, x) < 0 := by
    change W 1 x + ε * (‖x‖ / 2) ^ τ < 0
    linarith only [hsmall x hx, (lt_min_iff.mp hε').1, show W 1 x ≤ W 1 x₀ from hmax₀ hx]
  have hs : 0 ≤ F (u p, p) := by
    simp only [F, (hu p hp).2, zero_add]
    positivity
  obtain ⟨t, ht, hpt, x, hx, hz, hmax⟩ :=
    last_nonnegative_contact hk hp (hu p hp).1 hF hs he
  change W t x + ε * (‖x‖ / 2) ^ τ = 0 at hz
  have hx' : x ≠ 0 := by
    rintro rfl
    have hz' := hz
    rw [norm_zero, zero_div, Real.zero_rpow hτ.ne', mul_zero, add_zero] at hz'
    obtain ⟨y, hy, hpos⟩ := positive_near_zero hx hv (hd t ht) hz' hε hτ'
    exact hpos.not_ge ((hmax (subset_closure hy)).trans hz.le)
  refine ⟨x, ⟨hx, fun h => htest t ht x h ε hε hz hmax⟩, hx', ?_⟩
  by_contra! h
  have hcont : ContinuousOn (fun s => W s x) I :=
    hc.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn (fun _ hs => ⟨hs, hx⟩)
  have hd' := hm x hx
  rw [← interior_Icc] at hd'
  have hdiff : DifferentiableOn ℝ (fun s => W s x) (interior I) :=
    fun s hs => (differentiableAt_of_deriv_ne_zero
      ((hd' s hs).trans_lt (neg_neg_of_pos ha)).ne).differentiableWithinAt
  have hle : δ ≤ t - u x := by linarith only [h, hpt]
  have hdrop := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hcont hdiff hd'
    (u x) (Ioo_subset_Icc_self (hu x hx).1) t (Ioo_subset_Icc_self ht)
    (sub_nonneg.mp (hδ.le.trans hle))
  rw [(hu x hx).2, sub_zero, neg_mul] at hdrop
  linarith only [hdrop, mul_le_mul_of_nonneg_left hle ha.le, hz, hsmall x hx,
    (lt_min_iff.mp hε').2]

/-- The two inequalities of §3 hold at every point of the closure,
including zero if the piece accumulates there. The piece is expressed in
ambient coordinates, so the boundary away from zero is (closure V ∖ V) ∖ {0}. -/
theorem sliding_maximum_on_closure
    (hk : IsCompact (closure V)) (hv : ∀ y ∈ V, y ≠ 0)
    (hr : ∀ y ∈ closure V, ‖y‖ ≤ 2)
    (ha : 0 < a) (hτ : 0 < τ) (hτ' : τ < 1)
    (hc : ContinuousOn (fun q : ℝ × E => W q.1 q.2) (I ×ˢ closure V))
    (hd : ∀ t ∈ J, ContDiffAt ℝ 1 (W t) 0)
    (hm : ∀ x ∈ closure V, ∀ t ∈ J, deriv (fun s => W s x) t ≤ -a)
    (hu : ∀ x ∈ closure V, u x ∈ J ∧ W (u x) x = 0)
    (hend : ∀ x ∈ closure V, W 1 x < 0 ∧ 0 < W (-1) x)
    (htest : ∀ t ∈ J, ∀ x ∈ V, ∀ D : E → ℝ, D = W t ∨ D = -W t →
      ∀ ε : ℝ, 0 < ε → D x + ε * (‖x‖ / 2) ^ τ = 0 →
      ¬IsMaxOn (fun y => D y + ε * (‖y‖ / 2) ^ τ) (closure V) x)
    (p : E) (hp : p ∈ closure V) :
    let A := (closure V \ V) \ {(0 : E)}
    A.Nonempty ∧ sInf (u '' A) ≤ u p ∧ u p ≤ sSup (u '' A) := by
  intro A
  have hf := slide_upper_bound hk hv hr ha hτ hτ' hc hd hm hu (fun x hx => (hend x hx).1)
    (fun t ht x hx => htest t ht x hx _ (.inl rfl)) p hp
  have hneg {t : ℝ} (ht : t ∈ J) : -t ∈ J := ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
  let W' := fun t => -W (-t)
  have hc' : ContinuousOn (fun q : ℝ × E => W' q.1 q.2) (I ×ˢ closure V) := by
    have hc'' : Continuous (fun q : ℝ × E => (-q.1, q.2)) :=
      continuous_fst.neg.prodMk continuous_snd
    have hmap : MapsTo (fun q : ℝ × E => (-q.1, q.2)) (I ×ˢ closure V) (I ×ˢ closure V) :=
      fun q hq => ⟨⟨neg_le_neg hq.1.2, neg_le.mp hq.1.1⟩, hq.2⟩
    exact (hc.comp hc''.continuousOn hmap).neg
  have hm' (x) (hx : x ∈ closure V) (t) (ht : t ∈ J) :
      deriv (fun s => W' s x) t ≤ -a := by
    change deriv (fun s => -W (-s) x) t ≤ -a
    rw [deriv.fun_neg, deriv_comp_neg (fun s => W s x), neg_neg]
    exact hm x hx _ (hneg ht)
  have hu' (x) (hx : x ∈ closure V) : -u x ∈ J ∧ W' (-u x) x = 0 :=
    ⟨hneg (hu x hx).1, by simp only [W', neg_neg, Pi.neg_apply, (hu x hx).2, neg_zero]⟩
  have hb := slide_upper_bound (u := fun x => -u x) hk hv hr ha hτ hτ' hc'
    (fun _ ht => (hd _ (hneg ht)).neg) hm' hu'
    (fun x hx => neg_neg_of_pos (hend x hx).2)
    (fun t ht x hx => htest _ (hneg ht) x hx _ (.inr rfl)) p hp
  have hl : BddBelow (u '' A) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hu x hx.1.1).1.1.le
  have hh : BddAbove (u '' A) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hu x hx.1.1).1.2.le
  obtain ⟨x, hx, hx', _⟩ := hf 1 zero_lt_one
  refine ⟨⟨x, hx, hx'⟩, ?_, ?_⟩
  · by_contra! h
    obtain ⟨y, hy, hy', hlt⟩ := hb _ (sub_pos.mpr h)
    have hle : sInf (u '' A) ≤ u y := csInf_le hl ⟨y, ⟨hy, hy'⟩, rfl⟩
    linarith only [hle, hlt]
  · by_contra! h
    obtain ⟨y, hy, hy', hlt⟩ := hf _ (sub_pos.mpr h)
    have hle : u y ≤ sSup (u '' A) := le_csSup hh ⟨y, ⟨hy, hy'⟩, rfl⟩
    linarith only [hle, hlt]

end RemovableSingularityLean.RemovalCriteria
