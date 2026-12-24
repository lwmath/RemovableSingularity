/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbProfile
import Mathlib.Tactic.Linarith

/-!
# Terminal switches at the finite cutoff

The one-sided drop for an atom reaching the cutoff uses the mass
strictly between the two endpoints. This includes the case of two
atoms reaching the cutoff simultaneously. Summing over the distinct
atoms, with one axis per side, gives the uniform bound in the appendix.
-/

public section

open Finset MeasureTheory Real Filter Topology

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ T L J C : ℝ} {u : Bias}

/-- The finite set of terminal entries, counting both members of a
simultaneous pair. A fixed atom can attain the cutoff at most once. -/
@[expose] noncomputable def terminalAtoms (s : Finset ℝ) (x T : ℝ) : Finset ℝ := by
  classical
  exact s.filter fun y => y ≠ x ∧ ∃ u : Bias, entryTime x y u = T

theorem mem_terminalAtoms :
    y ∈ terminalAtoms s x T ↔ y ∈ s ∧ y ≠ x ∧ ∃ u : Bias, entryTime x y u = T := by
  classical
  rw [terminalAtoms, mem_filter]

theorem terminal_unique (hne : y ≠ x) (hu : entryTime x y u = T)
    {v : Bias} (hv : entryTime x y v = T) : u = v := by
  rcases hne.lt_or_gt with h | h
  · exact (strictAnti_entryTime h).injective (hu.trans hv.symm)
  · exact (strictMono_entryTime h).injective (hu.trans hv.symm)

/-- Strict preceding mass, using the endpoint forced by `y` and
the final length. -/
@[expose] noncomputable def terminalMass (s : Finset ℝ) (m : ℝ → ℝ) (x T y : ℝ) : ℝ :=
  if x < y then switchMass s m (y, y - T) else switchMass s m (y + T, y)

/-- One-sided terminal drop on the side where the entry is active. -/
@[expose] noncomputable def terminalDrop (s : Finset ℝ) (m k : ℝ → ℝ) (θ T x y : ℝ) : ℝ :=
  massDrop k (T ^ θ) (terminalMass s m x T y) (m y)

theorem entryMass_terminal (s : Finset ℝ) (m : ℝ → ℝ)
    (hne : y ≠ x) (hu : entryTime x y u = T) :
    entryMass s m x y u 0 = terminalMass s m x T y := by
  have ht := (entryTime_pos hne u).trans_eq hu
  simp only [entryMass, preceding, hu, entryTime_lt_iff _ _ _ ht,
    add_zero, terminalMass, switchMass]
  rw [entryTime] at hu
  split
  next h =>
    rw [ite_eq_left h, div_eq_iff (sub_pos.mpr (bias_lt_one u)).ne'] at hu
    rw [show x - (u : ℝ) * T = y - T by linarith only [hu],
      show x + (1 - (u : ℝ)) * T = y by linarith only [hu]]
  next h =>
    rw [ite_eq_right h, div_eq_iff (bias_pos u).ne'] at hu
    rw [show x - (u : ℝ) * T = y by linarith only [hu],
      show x + (1 - (u : ℝ)) * T = y + T by linarith only [hu]]

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hk : Continuous k) (hi : Integrable k)

include hm hx hk hi in
private theorem tendsto_terminal_active {l : Filter Bias} (hl : l ≤ 𝓝 u)
    (hy : y ∈ s) (hne : y ≠ x) (θ : ℝ) (hu : entryTime x y u = T)
    (he : ∀ᶠ v in l, entryTime x y v < entryTime x y u) :
    Tendsto (entryDrop s m k θ T x y) l (𝓝 (terminalDrop s m k θ T x y)) := by
  have h := tendsto_entryDrop_earlier hm hx hk hi hl hy hne θ hu.le he
  rw [hu, entryMass_terminal s m hne hu] at h
  exact h

private theorem tendsto_terminal_zero {l : Filter Bias} (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ : ℝ) (hu : entryTime x y u = T) (he : ∀ᶠ v in l, entryTime x y u < entryTime x y v) :
    Tendsto (entryDrop s m k θ T x y) l (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with v hv
  rw [entryDrop, ite_eq_right (hu.symm.trans_lt hv).not_gt]

include hm hx hk hi in
theorem tendsto_entryDrop_terminal_right (hy : y ∈ s) (hxy : x < y) (θ : ℝ)
    (hu : entryTime x y u = T) :
    Tendsto (entryDrop s m k θ T x y) (𝓝[<] u) (𝓝 (terminalDrop s m k θ T x y)) ∧
    Tendsto (entryDrop s m k θ T x y) (𝓝[>] u) (𝓝 0) := by
  have hlo : ∀ᶠ v in 𝓝[<] u, v < u := self_mem_nhdsWithin
  have hhi : ∀ᶠ v in 𝓝[>] u, u < v := self_mem_nhdsWithin
  exact ⟨tendsto_terminal_active hm hx hk hi nhdsWithin_le_nhds hy hxy.ne' θ hu
    (hlo.mono fun _ h => strictMono_entryTime hxy h),
    tendsto_terminal_zero s m k θ hu (hhi.mono fun _ h => strictMono_entryTime hxy h)⟩

include hm hx hk hi in
theorem tendsto_entryDrop_terminal_left (hy : y ∈ s) (hyx : y < x) (θ : ℝ)
    (hu : entryTime x y u = T) :
    Tendsto (entryDrop s m k θ T x y) (𝓝[<] u) (𝓝 0) ∧
    Tendsto (entryDrop s m k θ T x y) (𝓝[>] u) (𝓝 (terminalDrop s m k θ T x y)) := by
  have hlo : ∀ᶠ v in 𝓝[<] u, v < u := self_mem_nhdsWithin
  have hhi : ∀ᶠ v in 𝓝[>] u, u < v := self_mem_nhdsWithin
  exact ⟨tendsto_terminal_zero s m k θ hu (hlo.mono fun _ h => strictAnti_entryTime hyx h),
    tendsto_terminal_active hm hx hk hi nhdsWithin_le_nhds hy hyx.ne θ hu
      (hhi.mono fun _ h => strictAnti_entryTime hyx h)⟩

include hm hx in
theorem plusStart_le_terminalMass (hy : y ∈ terminalAtoms s x T) (hxy : x < y) :
    plusStart s m x y ≤ terminalMass s m x T y := by
  obtain ⟨_, hne, u, hu⟩ := mem_terminalAtoms.mp hy
  have ht := (entryTime_pos hne u).trans_eq hu
  rw [entryTime, ite_eq_left hxy, div_eq_iff (sub_pos.mpr (bias_lt_one u)).ne'] at hu
  have h : y - T < x := by linarith only [hu, mul_pos ht (bias_pos u)]
  rw [terminalMass, ite_eq_left hxy, switchMass]
  exact (le_add_of_nonneg_right (minusStart_pos hm hx _).le).trans_eq
    (switch_mass m hx hxy h)

include hm hx in
theorem minusStart_le_terminalMass (hy : y ∈ terminalAtoms s x T) (hyx : y < x) :
    minusStart s m x y ≤ terminalMass s m x T y := by
  obtain ⟨_, hne, u, hu⟩ := mem_terminalAtoms.mp hy
  have ht := (entryTime_pos hne u).trans_eq hu
  rw [entryTime, ite_eq_right hyx.not_gt, div_eq_iff (bias_pos u).ne'] at hu
  have h : x < y + T := by linarith only [hu, mul_pos ht (sub_pos.mpr (bias_lt_one u))]
  rw [terminalMass, ite_eq_right hyx.not_gt, switchMass]
  exact (le_add_of_nonneg_left (plusStart_pos hm hx _).le).trans_eq
    (switch_mass m hx h hyx)

include hm hx hk hi in
/-- The sum of all one-sided terminal drops is at most `6 C` when
the density is bounded by `C / J`. No multiplicity factor occurs
even when pairs reach the cutoff together. -/
theorem sum_terminalDrop_le (θ : ℝ) (ht : 0 < T) (hJ : 1 ≤ J) (hC : 0 ≤ C)
    (hs : ∀ v, k v ≠ 0 → v ∈ Set.Icc (L - J) (L + J)) (hb : ∀ v, k v ≤ C / J) :
    ∑ y ∈ terminalAtoms s x T, terminalDrop s m k θ T x y ≤ 6 * C := by
  let A := terminalAtoms s x T
  have hJ' : 0 < J := zero_lt_one.trans_le hJ
  have hw := div_nonneg hC hJ'.le
  have hd := rpow_pos_of_pos ht θ
  have hmem {y} (hy : y ∈ A) := (mem_terminalAtoms.mp hy).1
  have hl {y} (hy : y ∈ A) (hn : ¬ x < y) : y < x :=
    (le_of_not_gt hn).lt_of_ne (mem_terminalAtoms.mp hy).2.1
  have he : C / J * (1 + 2 * J) ≤ 3 * C := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hJ']
    nlinarith only [mul_le_mul_of_nonneg_left hJ hC]
  rw [← sum_filter_add_sum_filter_not A (fun y => x < y)]
  refine (add_le_add ?_ ?_).trans (show 3 * C + 3 * C ≤ 6 * C by linarith)
  · refine (sum_massDrop_le_profile hk hi hd hw hJ'.le hs hb (plusStart s m x)
      (terminalMass s m x T) (m := m)
      (fun y hy => (hm y (hmem (mem_filter.mp hy).1)).le)
      (fun y _ => plusStart_pos hm hx y)
      (fun _ hy => plusStart_le_terminalMass hm hx (mem_filter.mp hy).1 (mem_filter.mp hy).2)
      ?_).trans he
    intro a ha b hb' hn
    obtain ⟨ha', hxa⟩ := mem_filter.mp ha
    obtain ⟨hb'', hxb⟩ := mem_filter.mp hb'
    refine Set.Ioc_disjoint_Ioc.mpr ?_
    rcases hn.lt_or_gt with h | h
    · exact (min_le_left _ _).trans ((plusStart_order hm (hmem ha') hxa h).trans (le_max_right _ _))
    · exact (min_le_right _ _).trans ((plusStart_order hm (hmem hb'') hxb h).trans (le_max_left _ _))
  · refine (sum_massDrop_le_profile hk hi hd hw hJ'.le hs hb (minusStart s m x)
      (terminalMass s m x T) (m := m)
      (fun y hy => (hm y (hmem (mem_filter.mp hy).1)).le)
      (fun y _ => minusStart_pos hm hx y)
      (fun _ hy => minusStart_le_terminalMass hm hx (mem_filter.mp hy).1
        (hl (mem_filter.mp hy).1 (mem_filter.mp hy).2)) ?_).trans he
    intro a ha b hb' hn
    obtain ⟨ha', hxa⟩ := mem_filter.mp ha
    obtain ⟨hb'', hxb⟩ := mem_filter.mp hb'
    refine Set.Ioc_disjoint_Ioc.mpr ?_
    rcases hn.lt_or_gt with h | h
    · exact (min_le_right _ _).trans
        ((minusStart_order hm (hmem hb'') (hl hb'' hxb) h).trans (le_max_left _ _))
    · exact (min_le_left _ _).trans
        ((minusStart_order hm (hmem ha') (hl ha' hxa) h).trans (le_max_right _ _))

end RemovableSingularityLean.OrderedLine
