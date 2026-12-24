/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathList
public import RemovableSingularityLean.Weights.BandPathLift
public import RemovableSingularityLean.Weights.BandPathWindow
public import RemovableSingularityLean.Weights.BandPathWalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Forward and reverse continuation with room for both height losses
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

theorem band_path_extend {C K R U : ℝ} (hs : embedded_surface S)
    (hX : MapsTo X I S) (hr : ∀ t ∈ I, 0 < ‖X t‖)
    (hn : ∀ t ∈ I, ContDiffAt ℝ 1 n (X t) ∧
      ∀ᶠ z in 𝓝[S] (X t), gapBaseNormal S z z = n z ∨ gapBaseNormal S z z = -n z)
    (hw : ∀ a ∈ I, ∀ t ∈ I, intrinsicEDist S (X a) (X t) <
      ENNReal.ofReal (cappedRadius S (‖X a‖ / 100) (X a) / 16384 / 2) ∧
      ‖X a‖ ≤ 2 * ‖X t‖)
    (hC : 1 ≤ C) (hT : 0 < T) (hU : 2*C*T ≤ U) (hR : 2*C*U ≤ R)
    (hl : ∀ t ∈ I, ∀ j ∈ bandAtoms S (X t) (n (X t)) R, j ≠ 0 →
      ∃ e : E3, (e = n (X t) ∨ e = -n (X t)) ∧
        X t + (|j| * ‖X t‖) • e = bandPoint (X t) (n (X t)) j ∧
        tubeFixedHeight S (X t) e (cappedRadius S (‖X t‖ / 100) (X t) / 16384)
          (|j| * ‖X t‖) C K (1/4)) :
    ∀ t ∈ I, ∀ j ∈ bandAtoms S (X t) (n (X t)) U,
      ∃ a : E3 → ℝ, a (X t) = j ∧ bandContinuation S X n R a ∧
        (|j| ≤ T → |a (X 0)| ≤ U) ∧ (j = 0 → ∀ z, a z = 0) := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hur : U ≤ R := (le_mul_of_one_le_left hu.le (by linarith only [hC])).trans hR
  intro t ht j hj
  by_cases hj' : j = 0
  · subst j
    refine ⟨fun _ => 0,rfl,?_,fun _ => by simpa using hu.le,fun _ _ => rfl⟩
    intro u hu'
    refine ⟨contDiffAt_const,?_,by simpa using hu.le.trans hur⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [bandPoint] using hz
  obtain ⟨e,_,he,hf⟩ := hl t ht j ⟨hj.1.trans hur,hj.2⟩ hj'
  have hn' : ∀ y ∈ X '' I, ContDiffAt ℝ 1 n y ∧
      ∀ᶠ z in 𝓝[S] y, gapBaseNormal S z z = n z ∨ gapBaseNormal S z z = -n z := by
    rintro _ ⟨u,hu',rfl⟩
    exact hn u hu'
  have hxt := hr t ht
  have hb := div_pos (cappedRadius_pos hs (show 0 < ‖X t‖/100 by positivity) (hX ht))
    (by norm_num : (0:ℝ) < 16384)
  obtain ⟨a,ha,ha'⟩ := band_path_lift hs (hX ht) hxt hb he hf (mem_image_of_mem X ht) hn'
  have H (u) (hu' : u ∈ I) := ha' (X u) (mem_image_of_mem X hu') (hX hu')
    (hr u hu') (hw t ht u hu').1
  have hbound (u) (hu' : u ∈ I) : |a (X u)| ≤ 2*C*|j| := by
    apply (mul_le_mul_iff_left₀ (hr u hu')).mp
    refine (H u hu').2.2.trans ?_
    calc
      _ ≤ C * (|j| * (2 * ‖X u‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hw t ht u hu').2 (abs_nonneg _)) hc.le
      _ = _ := by ring
  refine ⟨a,ha,?_,fun hj₀ => (hbound 0 (left_mem_Icc.mpr zero_le_one)).trans
    ((mul_le_mul_of_nonneg_left hj₀ (by positivity)).trans hU),fun h => (hj' h).elim⟩
  intro u hu'
  exact ⟨(H u hu').1,(H u hu').2.1,(hbound u hu').trans
    ((mul_le_mul_of_nonneg_left hj.1 (by positivity)).trans hR)⟩


end RemovableSingularityLean.Weights
