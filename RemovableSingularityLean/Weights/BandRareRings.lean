/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareShell
public import RemovableSingularityLean.Weights.InitialSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear shell count in the logarithmic band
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

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

variable {c y w : E3} {C K b : ℝ}

open scoped ENNReal
open RemovalCriteria
local notation "E" => ENNReal.ofReal

theorem band_rare_rings {A : Set E3} {D : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hA : A ⊆ initialBand M 0)
    (h : ∀ j : ℕ, (∫⁻ y in A ∩ growthAnnulus j, E (W y) ∂radialMeasure) ≤ E D) :
    (∫⁻ y in A, E (W y) ∂radialMeasure) ≤ E ((3/2/log 2 + 1) * M * D) := by
  let L := 3 * M / 2 / log 2
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hL : 0 < L := by unfold L; positivity
  let F := Finset.range ⌈L⌉₊
  let V := fun j => A ∩ growthAnnulus j
  have hc : A ⊆ ⋃ j ∈ F, V j := by
    intro x hx
    obtain ⟨hn,ha,hb⟩ := hA hx
    have hu : ‖x‖ ≤ 1 := by
      rw [← log_le_log_iff hn zero_lt_one,log_one]
      unfold logRadius at ha
      linarith only [hm,ha]
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hn hu
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hx' : x ∈ growthAnnulus j := by
      rw [growthAnnulus,growthRadius,← mul_neg,exp_nat_mul,exp_neg,exp_log zero_lt_two,← one_div]
      rw [pow_succ,mul_one_div] at hj
      exact ⟨hj,hj'⟩
    refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_),hx,hx'⟩
    refine (lt_div_iff₀ hl).mpr ?_
    have hj₀ := (initial_annulus hx').2.1
    unfold initialScale at hj₀
    linarith only [hj₀,hb]
  have hF : (F.card : ℝ) ≤ (3/2/log 2 + 1)*M := by
    rw [show F.card = ⌈L⌉₊ from Finset.card_range _]
    refine (Nat.ceil_lt_add_one hL.le).le.trans ?_
    rw [add_mul,one_mul,show 3/2/log 2 * M = L by unfold L;ring]
    exact add_le_add le_rfl hM
  refine (lintegral_mono_set hc).trans ((band_rare_union F V
    (fun y => E (W y))).trans ((Finset.sum_le_sum (fun j (_ : j ∈ F) => h j)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hF hD)


end RemovableSingularityLean.Weights
