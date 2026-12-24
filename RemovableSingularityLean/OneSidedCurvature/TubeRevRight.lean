/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRevSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity

/-!
# Integrating the dyadic energy sum

§4. Restrict the sum to finitely many height bands before
interchanging summation and integration. Measurability of the
defect on the surface suffices at the perpendicular tie.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

theorem tube_rev_right {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {H f D : E3 → ℝ} {a η : ℝ},
      MeasurableSet S → 0 < a → η ∈ Ioo (0 : ℝ) 1 → (∀ x ∈ S, 0 < H x) →
      (∀ x ∈ S, 0 ≤ f x) → ContinuousOn H S → ContinuousOn f S →
      Measurable (S.domRestrict D) → ∀ N : ℕ,
      let t := fun j : ℕ => a / 2 ^ j
      (∑ j ∈ Finset.range N, E (t j ^ (-(p + η))) *
        ∫⁻ y in S, tubeRayEnergy H f D (t j) η y ∂μ) ≤
        E C * ∫⁻ y in S, E (H y ^ (-p) * (f y / H y) ^ (2 + η) +
          H y ^ (-(p + η)) * D y ^ 2) ∂μ := by
  obtain ⟨C,hC,hb⟩ := tube_rev_sum hp
  refine ⟨C,hC,?_⟩
  intro S H f D a η hm ha hη hH hf hch hcf hd N t
  let G := fun j y => E (t j ^ (-(p + η))) * tubeRayEnergy H f D (t j) η y
  have hh : Measurable (fun x : S => H x) :=
    (continuousOn_iff_continuous_domRestrict.mp hch).measurable
  have hpow : Measurable (fun x : S => f x ^ (2 + η)) :=
    (continuousOn_iff_continuous_domRestrict.mp (hcf.rpow_const
      (fun _ _ => Or.inr (add_pos zero_lt_two hη.1).le))).measurable
  have hg (j) (_ : j ∈ Finset.range N) : AEMeasurable (G j) ((μ).restrict S) := by
    refine aemeasurable_restrict_of_measurable_subtype hm (measurable_const.mul ?_)
    exact Measurable.ite (measurableSet_lt hh measurable_const)
      (((hd.pow_const 2).add (hpow.div_const (t j ^ 2))).ennreal_ofReal) measurable_const
  have he (j) (_ : j ∈ Finset.range N) :
      E (t j ^ (-(p + η))) * (∫⁻ y in S, tubeRayEnergy H f D (t j) η y ∂μ) =
        ∫⁻ y in S, G j y ∂μ :=
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [Finset.sum_congr rfl he,← lintegral_finsetSum' _ hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' hm fun x hx => hb ha hη (hH x hx) (hf x hx) N


end RemovableSingularityLean.OneSidedCurvature
