/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandStepCosts
public import RemovableSingularityLean.Weights.BandSheetIteration
public import RemovableSingularityLean.Weights.BandPsiBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of the old weight through the later counts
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

open scoped ENNReal
local notation "E" => ENNReal.ofReal
variable {α ε c J D H η τ : ℝ} {k φ : ℝ → ℝ} {j : ℕ}

theorem band_rare_nesting (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1) / δ l ≤ 1 / 4) (hM : 0 ≤ M)
    (hij : i < j) (hx : x ∈ S ∩ countBand M j)
    (hcut : bandCutoff (δ j*M) ≤ relativeCurvatureRadius S x) :
    x ∈ S ∩ countBand M (i+1) ∧
      bandCutoff (δ (i+1)*M) ≤ relativeCurvatureRadius S x ∧
      x ∈ countDomain S M δ (i+1) := by
  have ha : Antitone (fun l => δ (l+1)) := antitone_nat_of_succ_le fun l => by
    have H := (div_le_iff₀ (hd (l+1))).mp (hstep (l+1) (by omega))
    linarith only [H,hd (l+1)]
  have he : δ j ≤ δ (i+1) := by
    obtain _|j := j
    · omega
    exact ha (Nat.le_of_succ_le_succ hij)
  have hc : bandCutoff (δ (i+1)*M) ≤ relativeCurvatureRadius S x := by
    refine le_trans ?_ hcut
    rw [bandCutoff,bandCutoff,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right he hM]
  have hx' : x ∈ S ∩ countBand M (i+1) := by
    have hl : ((i+1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨hx.1,hx.2.1,by linarith only [hx.2.2.1,hl],by linarith only [hx.2.2.2,hl]⟩
  have ht : 0 < bandCutoff (δ (i+1)*M) := exp_pos _
  exact ⟨hx',hc,hx',Or.inr (by linarith only [hc,ht])⟩

theorem band_rare_later {U : ℕ → ℝ} (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1) / δ l ≤ 1 / 4) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hij : i ≤ j) (hi : 0 ≤ U i)
    (h : ∀ l, i ≤ l → l < j → U (l+1) ≤ D * exp (c * (δ (l+1)*M)) * U l) :
    U j ≤ D^(j-i) * exp (2*c*(δ (i+1)*M)) * U i := by
  suffices U j ≤ D^(j-i) * exp (2*c*(δ (i+1)*M) - 2*c*(δ (j+1)*M)) * U i by
    have hj := hd (j+1)
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self _ (by positivity))) (by positivity)) hi)
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hh := ih (fun l hl hl' => h l hl (Nat.lt_succ_of_lt hl'))
    refine (h j hj (Nat.lt_succ_self _)).trans
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
    rw [show j+1-i = j-i+1 by omega,pow_succ]
    have he : c*(δ (j+1)*M) + (2*c*(δ (i+1)*M) - 2*c*(δ (j+1)*M)) ≤
        2*c*(δ (i+1)*M) - 2*c*(δ (j+1+1)*M) := by
      have hh' := (div_le_iff₀ (hd (j+1))).mp (hstep (j+1) (by omega))
      have ht := hd (j+1)
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' hM) hc,
        show 0 ≤ c * (δ (j+1)*M) by positivity]
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr he) (show 0 ≤ D^(j-i)*D by positivity)) hi
    rw [exp_add] at H
    exact le_trans (le_of_eq (by ring)) H


end RemovableSingularityLean.Weights
