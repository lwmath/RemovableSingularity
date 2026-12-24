/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Splitting the wall iteration by height and radius

§4. Low points lie in the large-radius comparison
region or in the small-radius tail. At high points the height
weight is bounded by the value at the threshold.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal
local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem tube_wall_iter_split {S T K : Set E3} {h : E3 → ℝ} {d ρ τ V p η A F : ℝ}
    (hρ : 0 < ρ) (ht : 0 < τ) (hp : 0 < p) (ha : 0 < A) (hf : 0 < F)
    (hT : T ⊆ S) (hV : μ S ≤ E V) (hk : ∀ x ∈ T, h x ≤ ρ ^ 4 → x ∈ K) :
    let f := fun x => E ((h x + τ) ^ (-p))
    let L := {x ∈ T | h x ≤ ρ ^ 4 ∧ 4 * ρ < cappedRadius S d x}
    let U := {x ∈ S ∩ K | cappedRadius S d x < 6 * ρ}
    (∫⁻ x in L, f x ∂μ) ≤ E F * (∫⁻ x in U, f x ∂μ) →
    (∫⁻ x in U, f x ∂μ) ≤ E (A * (6 * ρ) ^ (2 + η)) * (∫⁻ x in S, f x ∂μ) →
    (∫⁻ x in T, f x ∂μ) ≤ E ((F + 1) * (A * (6 * ρ) ^ (2 + η))) * (∫⁻ x in S, f x ∂μ) +
      E ((ρ ^ 4) ^ (-p)) * E V := by
  intro f L U hL hU
  let H := {x ∈ S | ρ ^ 4 < h x}
  have hcov : T ⊆ (L ∪ U) ∪ H := by
    intro x hx
    rcases le_or_gt (h x) (ρ ^ 4) with hlow | hhigh
    · left
      rcases lt_or_ge (4 * ρ) (cappedRadius S d x) with hr | hr
      · exact Or.inl ⟨hx,hlow,hr⟩
      exact Or.inr ⟨⟨hT hx,hk x hx hlow⟩,hr.trans_lt (by linarith only [hρ])⟩
    exact Or.inr ⟨hT hx,hhigh⟩
  have hhigh : (∫⁻ x in H, f x ∂μ) ≤ E ((ρ ^ 4) ^ (-p)) * E V := by
    calc
      _ ≤ ∫⁻ _ in H, E ((ρ ^ 4) ^ (-p)) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow_of_nonpos (pow_pos hρ _)
          (hx.2.le.trans (le_add_of_nonneg_right ht.le)) (neg_nonpos.mpr hp.le)
      _ = _ * μ H := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right ((measure_mono (show H ⊆ S from fun _ hx => hx.1)).trans hV) _
  refine (lintegral_mono_set hcov).trans ((lintegral_union_le f (L ∪ U) H).trans
    (add_le_add ?_ hhigh))
  calc
    _ ≤ (∫⁻ x in L, f x ∂μ) + ∫⁻ x in U, f x ∂μ := lintegral_union_le f L U
    _ ≤ (E F + 1) * (∫⁻ x in U, f x ∂μ) := by
      rw [add_mul,one_mul]
      exact add_le_add_left hL _
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul' (by positivity : 0 ≤ A * (6 * ρ) ^ (2 + η)),
        ENNReal.ofReal_add hf.le zero_le_one,ENNReal.ofReal_one,mul_assoc]
      exact mul_le_mul_right hU _

end RemovableSingularityLean.OneSidedCurvature
