/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.OrderedLine.EdgeCancellation
public import RemovableSingularityLean.Weights.BandBiasReflect

/-!
# Reversing the normal after truncation

§6. Reverse the labels, masses and both fields
simultaneously. The bias reflection used for the count also preserves
the interior and mixed averages, including coincident entry times.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine MeasureTheory Finset

private theorem band_line_bias {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Bias → E) :
    (∫ u, F u ∂biasMeasure) = ∫ u, F (reflectBias u) ∂biasMeasure := by
  let f := Function.extend (Subtype.val : Bias → ℝ) F (fun _ => 0)
  have he (u : Bias) : f u = F u := Subtype.val_injective.extend_apply _ _ _
  have h := (band_bias_reflect f True).trans (band_bias_reflect f False).symm
  simp only [ite_true,ite_false] at h
  change (∫ u : Bias, f u ∂biasMeasure) = ∫ u, f (reflectBias u) ∂biasMeasure at h
  simpa only [he] using h

theorem band_line_reflect (s : Finset ℝ) (m k : ℝ → ℝ) (θ T : ℝ)
    (Y Z : ℝ → E3) (x : ℝ) :
    let r := s.image Neg.neg
    let n := fun z => m (-z)
    let V := fun z => Z (-z)
    interiorAverage r n k θ T V (-x) = interiorAverage s m k θ T Z x ∧
    edgeAverage r n k θ T (fun _ _ z => Y (-z)) V (-x) =
      edgeAverage s m k θ T (fun _ _ => Y) Z x := by
  intro r n V
  constructor
  · rw [interiorAverage,interiorAverage,lengthRange_coe,band_line_bias]
    apply congrArg (θ • ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have he (a : ℝ) (b : Bias) (l : Finset ℝ) :
        l.filter (fun y => a - (b:ℝ)*t ≤ y ∧ y ≤ a + (1-(b:ℝ))*t) =
        l.filter (fun y => entryTime a y b ≤ t) := by
      ext y
      rw [mem_filter,mem_filter,entryTime_le_iff _ _ _ ht.1.le]
    simp only [intervalMass,he,r,filter_image,entryTime_reflect,
      sum_image neg_injective.injOn,n,V,neg_neg]
  rw [edgeAverage,edgeAverage,band_line_bias]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [r,filter_image,ne_eq,neg_inj,entryTime_reflect,sum_image neg_injective.injOn,
    entryDensity,entryMass,entryMean,preceding_reflect,n,V,neg_neg]

end RemovableSingularityLean.Weights
