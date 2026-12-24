/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Short competitors for the intrinsic distance

§2. The variation of a continuous rectifiable competitor is a continuous
parameter, even if the competitor pauses. Its image is the entire interval
from zero to the length. The natural parametrization there is 1-Lipschitz.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set OneSidedCurvature

private theorem lipschitzOnWith_of_unit_speed {γ : ℝ → E3} {s : Set ℝ}
    (h : HasUnitSpeedOn γ s) : LipschitzOnWith 1 γ s := by
  have hle {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
      edist (γ a) (γ b) ≤ edist a b := by
    refine (eVariationOn.edist_le γ (s := s ∩ Icc a b)
      ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩).trans ?_
    rw [h ha hb, NNReal.coe_one, one_mul, edist_dist, dist_comm a b, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  intro a ha b hb
  rw [ENNReal.coe_one, one_mul]
  rcases le_total a b with hab | hba
  · exact hle ha hb hab
  · rw [edist_comm, edist_comm a b]
    exact hle hb ha hba

/-- A strict upper bound on the intrinsic distance gives a path in the surface
with the same strict bound on its duration and speed at most one. -/
theorem exists_short_path_of_intrinsicEDist_lt {S : Set E3} {x y : E3} {R : ℝ}
    (h : intrinsicEDist S x y < ENNReal.ofReal R) :
    ∃ (L : ℝ) (γ : ℝ → E3), 0 ≤ L ∧ L < R ∧ γ 0 = x ∧ γ L = y ∧
      MapsTo γ (Icc 0 L) S ∧ LipschitzOnWith 1 γ (Icc 0 L) := by
  unfold intrinsicEDist at h
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp h
  obtain ⟨hs, hl⟩ := iInf_lt_iff.mp hp
  have hb : BoundedVariationOn p.extend (Icc 0 1) := hl.ne_top
  have hv := hb.locallyBoundedVariationOn
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  let v := variationOnFromTo p.extend (Icc 0 1) 0
  let γ := naturalParameterization p.extend (Icc 0 1) 0
  have hc : ContinuousOn v (Icc 0 1) := fun t ht =>
    (hb.continuousWithinAt_variationOnFromTo_iff h₀ ht).mpr (p.continuous_extend.continuousOn t ht)
  have he {t : ℝ} (ht : t ∈ Icc 0 1) : γ (v t) = p.extend t :=
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero hv h₀ ht)
  have hz : v 0 = 0 := variationOnFromTo.self _ _ _
  have hi : v '' Icc 0 1 = Icc 0 (v 1) := by
    rw [hc.image_Icc_of_monotoneOn zero_le_one (variationOnFromTo.monotoneOn hv h₀), hz]
  refine ⟨v 1, γ, variationOnFromTo.nonneg_of_le _ _ zero_le_one, ?_, ?_,
    (he h₁).trans p.extend_one, ?_, ?_⟩
  · dsimp only [v]
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    exact ENNReal.toReal_lt_of_lt_ofReal hl
  · exact (congrArg γ hz.symm).trans ((he h₀).trans p.extend_zero)
  · rw [← hi]
    rintro _ ⟨t, ht, rfl⟩
    rw [he ht, p.extend_apply ht]
    exact hs (mem_range_self _)
  · rw [← hi]
    exact lipschitzOnWith_of_unit_speed (has_unit_speed_naturalParameterization p.extend hv h₀)

end RemovableSingularityLean.LocalGeometry
