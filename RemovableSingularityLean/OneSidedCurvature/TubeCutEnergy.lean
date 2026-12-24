/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutScale
public import RemovableSingularityLean.OneSidedCurvature.TubeBallMass
import RemovableSingularityLean.OneSidedCurvature.TubeBallPacking
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Energy of the harmonic cutoff in the low-height region

§4. Integrate the upper bounds for the cutoff and its
tangential gradient over the intrinsic tubes. Only these majorants
need to be measurable. Each scale uses the same outer energy.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem tube_cut_energy {S Z : Set E3} {H ζ : E3 → ℝ} {C t : ℝ} {n : ℕ} {W : ℝ≥0∞}
    (hs : embedded_surface S) (hz : Z.Finite) (hH : ContinuousOn H S)
    (hc : 0 < C) (ht : 0 < t) (hn : 0 < n) :
    let V := fun j : ℕ => {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (tubeCutScale j * t)}
    let a := fun j : ℕ => (4 * (1 / ((j : ℝ) + 1) / tubeCutSum n / (tubeCutScale j * t))) ^ 2
    (∀ j ≤ n, (∫⁻ y in V j, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
      E ((tubeCutScale j * t) ^ 2) * (E (C * (1 + Real.log (tubeCutScale j))) * W)) →
    (∀ y ∈ S, ζ y ^ 2 ≤ (V n).indicator (fun _ => (1 : ℝ)) y) →
    (∀ y ∈ S, ‖gapBaseGradient S ζ y‖ ^ 2 ≤
      ∑ j ∈ Finset.range n, (V (j + 1)).indicator (fun _ => a j) y) →
    (∫⁻ y in {y ∈ S | H y < 2 * t}, E (ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) ∂μ) ≤
      E (C * ((tubeCutScale n * t) ^ 2 * (1 + Real.log (tubeCutScale n)) +
        2048 / tubeCutSum n)) * W := by
  intro V a hv hζ hg
  let A := {y ∈ S | H y < 2 * t}
  let B := fun j => (tubeCutScale j * t) ^ 2 * (1 + Real.log (tubeCutScale j))
  let u := fun j b => (V j).indicator (fun _ => E b)
  have hA : MeasurableSet A := by
    have hm : Measurable (fun y : S => H y) :=
      (continuousOn_iff_continuous_domRestrict.mp hH).measurable
    have he : A = ((↑) : S → E3) '' {y : S | H y < 2 * t} := by
      ext y
      exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩⟩
    rw [he]
    exact (measurableSet_gap_surface hs).subtype_image (measurableSet_lt hm measurable_const)
  have hV (j) : MeasurableSet (V j) := by
    have he : V j = ⋃ z ∈ Z, {y ∈ S | intrinsicEDist S z y < E (tubeCutScale j * t)} := by
      ext y
      refine ⟨fun ⟨hy,z,hz',h⟩ => mem_iUnion₂.mpr ⟨z,hz',hy,h⟩,fun h => ?_⟩
      obtain ⟨z,hz',hy,h⟩ := mem_iUnion₂.mp h
      exact ⟨hy,z,hz',h⟩
    rw [he]
    exact hz.measurableSet_biUnion fun z _ => tube_ball_measurable hs z _
  have hu (j b) : Measurable (u j b) := measurable_const.indicator (hV j)
  have hbound (j) (hj : j ≤ n) (b : ℝ) (hb : 0 ≤ b) :
      (∫⁻ y in A, u j b y ∂μ) ≤ E (b * B j) * (E C * W) := by
    have harea : μ (V j ∩ A) ≤ E ((tubeCutScale j * t) ^ 2) *
        (E (C * (1 + Real.log (tubeCutScale j))) * W) := by
      refine le_trans ?_ (hv j hj)
      have he := setLIntegral_congr_fun («μ» := μ) (f := A.indicator (fun _ => (1 : ℝ≥0∞)))
        (g := fun y => if H y < 2 * t then 1 else 0) (hV j) (fun y hy => by
          simp [A,Set.indicator,hy.1])
      rw [lintegral_indicator_const hA, one_mul, Measure.restrict_apply hA, inter_comm] at he
      exact he.le
    unfold u B
    rw [lintegral_indicator_const (hV j),Measure.restrict_apply (hV j)]
    refine (mul_le_mul_right harea _).trans_eq ?_
    rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul hc.le]
    ac_rfl
  have ha (j) : 0 ≤ a j := sq_nonneg _
  have hB (j) : 0 ≤ B j := mul_nonneg (sq_nonneg _)
    (add_nonneg zero_le_one (Real.log_nonneg (one_le_two.trans (tube_cut_scale j).1)))
  have he (j b y) : E ((V j).indicator (fun _ => b) y) = u j b y := by
    by_cases h : y ∈ V j <;> simp [h,u]
  refine le_trans (b := ∫⁻ y in A,
    u n 1 y + ∑ j ∈ Finset.range n, u (j + 1) (a j) y ∂μ) (setLIntegral_mono' hA ?_) ?_
  · intro y hy
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine add_le_add ((ENNReal.ofReal_le_ofReal (hζ y hy.1)).trans_eq (he n 1 y))
      ((ENNReal.ofReal_le_ofReal (hg y hy.1)).trans_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => indicator_nonneg (fun _ _ => ha j) _)]
    exact Finset.sum_congr rfl fun j _ => he _ _ _
  rw [lintegral_add_left (hu n 1), lintegral_finsetSum _ (fun j _ => hu (j + 1) (a j))]
  refine (add_le_add (hbound n le_rfl 1 zero_le_one)
    (Finset.sum_le_sum fun j hj => hbound (j + 1) (Finset.mem_range.mp hj) (a j) (ha j))).trans ?_
  have hpos : ∀ j ∈ Finset.range n, 0 ≤ a j * B (j + 1) := fun j _ => mul_nonneg (ha j) (hB _)
  rw [one_mul,← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg hpos,← add_mul,
    ← ENNReal.ofReal_add (hB _) (Finset.sum_nonneg hpos), ENNReal.ofReal_mul hc.le,
    mul_assoc (E C), mul_left_comm (E C)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (tube_cut_sum_cost hn ht))) _

end RemovableSingularityLean.OneSidedCurvature
