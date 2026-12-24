/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSwitchMatch
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable mass rectangles and their finite exchange sum

§6. Both upper integration limits move with the base
point and the inner mass uses strict comparisons at all entries.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory OrderedLine Finset LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {X : Type} [MeasurableSpace X] {s : Finset ℝ} {a m : X → ℝ → ℝ}
  {g : ℝ → ℝ} {T : ℝ}

private theorem band_cube_measurable_interval {r : X → ℝ} {f : X → ℝ → ℝ}
    (hr : Measurable r) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ t in Ioc 0 (r x), f x t) := by
  have hb : MeasurableSet {p : X × ℝ | p.2 ∈ Ioc 0 (r p.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hr.comp measurable_fst))
  have hh := ((hf.indicator hb).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hh using 1
  funext p
  exact (integral_indicator (f := f p) (μ := volume) (s := Ioc 0 (r p)) measurableSet_Ioc).symm

private theorem band_cube_measurable_rectangle {d σ r t : X → ℝ} (hg : Continuous g)
    (hd : Measurable d) (hσ : Measurable σ) (hr : Measurable r) (ht : Measurable t) (θ : ℝ) :
    Measurable (fun x => bandCubeRectangle g θ (d x) (σ x) (r x) (t x)) := by
  let f := fun (x : X) u v => g (-log ((σ x + u + v) * d x ^ θ)) / (σ x + u + v) ^ 2
  have hh : Measurable (fun p : (X × ℝ) × ℝ => f p.1.1 p.1.2 p.2) := by
    have hc : Measurable (fun p : (X × ℝ) × ℝ => p.1.1) :=
      measurable_fst.comp measurable_fst
    have he := ((hσ.comp hc).add (measurable_snd.comp measurable_fst)).add measurable_snd
    exact (hg.measurable.comp (he.mul ((hd.comp hc).pow_const θ)).log.neg).div (he.pow_const 2)
  exact band_cube_measurable_interval (f := fun x u => ∫ v in Ioc 0 (t x), f x u v) hr
    (band_cube_measurable_interval (f := fun p : X × ℝ => f p.1 p.2) (ht.comp measurable_fst) hh)

theorem band_cube_switch_measurable (hg : Continuous g)
    (ha : ∀ i ∈ s, Measurable (fun x => a x i)) (hm : ∀ i ∈ s, Measurable (fun x => m x i))
    {P : X → Bilin} {Y : X → ℝ → E3}
    (hP : ∀ i ∈ s, ∀ j ∈ s, Measurable (fun x => P x (Y x i - Y x j) (Y x i - Y x j)))
    (θ T : ℝ) :
    Measurable (fun x => bandCubeSwitch s (a x) (m x) g θ T (P x) (Y x)) := by
  unfold bandCubeSwitch
  refine Finset.measurable_fun_sum _ fun i hi => Finset.measurable_fun_sum _ fun j hj => ?_
  let d := fun x => a x i - a x j
  let u := fun x => (0-a x j)/d x
  let σ := fun x => ∑ z ∈ s with a x j < a x z ∧ a x z < a x i, m x z
  have hd : Measurable d := (ha i hi).sub (ha j hj)
  have hu : Measurable u := (measurable_const.sub (ha j hj)).div hd
  have hσ : Measurable σ := by
    simp only [σ,sum_filter]
    exact Finset.measurable_fun_sum _ fun z hz => Measurable.ite
      ((measurableSet_lt (ha j hj) (ha z hz)).inter (measurableSet_lt (ha z hz) (ha i hi)))
        (hm z hz) measurable_const
  have hb : MeasurableSet {x | 0 < a x i ∧ a x j < 0 ∧ u x ∈ Ioo (1/4:ℝ) (3/4) ∧ d x < T} :=
    (measurableSet_lt measurable_const (ha i hi)).inter
      ((measurableSet_lt (ha j hj) measurable_const).inter
        ((hu measurableSet_Ioo).inter (measurableSet_lt hd measurable_const)))
  exact Measurable.ite hb ((((measurable_const.mul hu).mul (measurable_const.sub hu)).mul
    (hP i hi j hj)).mul (band_cube_measurable_rectangle hg hd hσ (hm i hi) (hm j hj) θ))
    measurable_const

end RemovableSingularityLean.Weights
