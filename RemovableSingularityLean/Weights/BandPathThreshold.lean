/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Room for a reverse continuation followed by a forward continuation
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_path_threshold {d : ℝ} (hd : 0 < d) (K : ℝ) :
    ∀ᶠ M : ℝ in atTop, bandIntermediate (d*M) ≤ 1/4 ∧
      K * bandLength (d*M) ≤ bandIntermediate (d*M) := by
  filter_upwards [eventually_ge_atTop ((1000*(|K|+1))/d)] with M hM
  have H := (div_le_iff₀' hd).mp hM
  rw [band_intermediate,bandLength]
  constructor
  · rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [H,abs_nonneg K,add_one_le_exp ((1/1000+1/20)/2 * (d*M))])
  rw [← le_div_iff₀ (exp_pos _),← exp_sub]
  exact le_trans (by linarith only [H,le_abs_self K,abs_nonneg K]) (add_one_le_exp _)

theorem band_path_domain (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, ‖n‖ = 1 → ∀ t ∈ bandAtoms S x n (bandIntermediate (δ (i+1)*M)),
        bandPoint x n t ∈ countDomain S M δ i := by
  obtain ⟨_,_,_,_,hcomp⟩ := h
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  have hprev : ∀ᶠ M : ℝ in atTop, i ≠ 0 →
      2 * bandCutoff (δ i*M) ≤ bandCutoff (δ (i+1)*M) / 20 := by
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ hne => (hne hi).elim
    filter_upwards [band_previous_cutoff (hd i) (hd (i+1)) (hstep i (by omega))] with M hm
    exact fun _ => hm
  filter_upwards [hcomp _ (hd (i+1)) 1 (1/4) (by norm_num),hprev] with M hm hM
  intro x hx n hn t ht
  have hcut := hx.2.resolve_left (by omega)
  have hc : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
  have hr : 0 < ‖x‖ := hx.1.2.1
  have H := (hm x ⟨hx.1.1,count_band_subset _ _ hx.1.2⟩).1 (by linarith only [hc,hcut])
    _ ht.2 (by rw [band_point_dist hn,one_mul]; exact mul_le_mul_of_nonneg_right ht.1 hr.le)
  have hy := count_band_return hx.1.2 H.1
  refine ⟨⟨ht.2,hy⟩,?_⟩
  by_cases hi : i = 0
  · exact Or.inl hi
  have hl : 0 < bandCutoff (δ i*M) := Real.exp_pos _
  have hb := count_band_radius hr hy.1 hcut H.1 H.2
  exact Or.inr (by linarith only [hM hi,hb,hl])


end RemovableSingularityLean.Weights
