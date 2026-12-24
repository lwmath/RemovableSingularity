/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Translation and reflection of arclength integrals

§5. Both coordinate changes preserve Lebesgue measure.
Reflection exchanges the open and closed ends of the interval, which
does not affect the integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_walk_translate (h : ℝ → ℝ≥0∞) (u v a : ℝ) :
    (∫⁻ z in Ioc u v, h z) = ∫⁻ t in Ioc (a+u) (a+v), h (t-a) := by
  rw [(measurePreserving_sub_right volume a).setLIntegral_comp_emb
    (MeasurableEquiv.subRight a).measurableEmbedding h (Ioc (a+u) (a+v)),
    image_sub_const_Ioc,add_sub_cancel_left,add_sub_cancel_left]

theorem flux_walk_reflect (h : ℝ → ℝ≥0∞) (u v l : ℝ) :
    (∫⁻ z in Ioc (l-v) (l-u), h z) = ∫⁻ t in Ioc u v, h (l-t) := by
  rw [(volume.measurePreserving_sub_left l).setLIntegral_comp_emb
    (MeasurableEquiv.subLeft l).measurableEmbedding h (Ioc u v),
    image_const_sub_Ioc,Measure.restrict_congr_set Ico_ae_eq_Ioc]

end RemovableSingularityLean.IntrinsicFlux
