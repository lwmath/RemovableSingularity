/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeEntries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Measurability in the center of the normal segment

§6. Work with the finite label set of one
fixed patch. The mass coordinate on the entering atom has a variable
upper limit, represented by an indicator before integration.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine Finset
open scoped RealInnerProductSpace

variable {X : Type} [MeasurableSpace X] {s : Finset ℝ} {a m : X → ℝ → ℝ}
  {k : ℝ → ℝ} {Z Q : X → ℝ → E3}

private theorem band_cube_entry_time {y : ℝ} (ha : Measurable (fun x => a x y)) :
    Measurable (fun p : X × Bias => entryTime 0 (a p.1 y) p.2) := by
  have h : Measurable (fun p : X × Bias => a p.1 y) := ha.comp measurable_fst
  have hu : Measurable (fun p : X × Bias => (p.2:ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_const h)
    ((h.sub measurable_const).div (measurable_const.sub hu)) ((measurable_const.sub h).div hu)

theorem band_cube_H_measurable (ha : ∀ y ∈ s, Measurable (fun x => a x y))
    (hm : ∀ y ∈ s, Measurable (fun x => m x y))
    (hZ : ∀ y ∈ s, Measurable (fun x => Z x y))
    (hk : Continuous k) (θ T : ℝ) :
    Measurable (fun x => ∫ u, bandH k θ s (a x) (m x) T (Z x) u ∂biasMeasure) := by
  let U := fun p : (X × Bias) × ℝ =>
    s.filter (fun y => entryTime 0 (a p.1.1 y) p.1.2 ≤ p.2)
  have hc (y) (hy : y ∈ s) : MeasurableSet {p : (X × Bias) × ℝ |
      entryTime 0 (a p.1.1 y) p.1.2 ≤ p.2} :=
    measurableSet_le ((band_cube_entry_time (a := a) (y := y) (ha y hy)).comp
      measurable_fst) measurable_snd
  have hσ : Measurable (fun p => ∑ y ∈ U p, m p.1.1 y) := by
    simp only [U,sum_filter]
    exact Finset.measurable_fun_sum _ fun y hy => Measurable.ite (hc y hy)
      ((hm y hy).comp (measurable_fst.comp measurable_fst)) measurable_const
  have hv : Measurable (fun p => bandMean (U p) (m p.1.1) (Z p.1.1)) := by
    refine hσ.inv.smul ?_
    simp only [U,sum_filter]
    exact Finset.measurable_fun_sum _ fun y hy => Measurable.ite (hc y hy)
      (((hm y hy).smul (hZ y hy)).comp (measurable_fst.comp measurable_fst)) measurable_const
  have hK : Measurable (fun p => k (-log ((∑ y ∈ U p, m p.1.1 y) * p.2 ^ θ)) * (θ / p.2)) :=
    (hk.measurable.comp (hσ.mul (measurable_snd.pow_const θ)).log.neg).mul
      (measurable_const.div measurable_snd)
  have hh : StronglyMeasurable (fun p : X × Bias =>
      bandH k θ s (a p.1) (m p.1) T (Z p.1) p.2) :=
    (hK.smul hv).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 T))
  exact (hh.integral_prod_right' (ν := biasMeasure)).measurable

theorem band_cube_A_measurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {V : X → ℝ → E} (ha : ∀ y ∈ s, Measurable (fun x => a x y))
    (hm : ∀ y ∈ s, Measurable (fun x => m x y))
    (hV : ∀ y ∈ s, Measurable (fun x => V x y))
    (hi : Integrable k) (θ T : ℝ) :
    Measurable (fun x => ∫ u, bandA k θ s 0 (a x) (m x) T (V x) u ∂biasMeasure) := by
  let r := fun y (p : X × Bias) => entryTime 0 (a p.1 y) p.2
  have hr (y) (hy : y ∈ s) : Measurable (r y) := band_cube_entry_time (a := a) (y := y) (ha y hy)
  have hh : Measurable (fun p : X × Bias =>
      bandA k θ s 0 (a p.1) (m p.1) T (V p.1) p.2) := by
    simp only [bandA,bandBoundary,sum_filter]
    refine Finset.measurable_fun_sum _ fun y hy => Measurable.ite ((MeasurableSet.const _).inter
      (measurableSet_lt (hr y hy) measurable_const)) ?_ measurable_const
    have hp : Measurable (fun p => ∑ z ∈ s, if r z p < r y p then m p.1 z else 0) :=
      Finset.measurable_fun_sum _ fun z hz => Measurable.ite
        (measurableSet_lt (hr z hz) (hr y hy)) ((hm z hz).comp measurable_fst) measurable_const
    have hK := (continuous_cumulative hi).measurable
    have ht := (hr y hy).pow_const θ
    exact ((hK.comp (hp.mul ht).log.neg).sub
      (hK.comp ((hp.add ((hm y hy).comp measurable_fst)).mul ht).log.neg)).smul
      ((hV y hy).comp measurable_fst)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := biasMeasure)).measurable

theorem band_cube_mixed_measurable (ha : ∀ y ∈ s, Measurable (fun x => a x y))
    (hm : ∀ y ∈ s, Measurable (fun x => m x y))
    (hQ : ∀ y ∈ s, Measurable (fun x => Q x y))
    (hZ : ∀ y ∈ s, Measurable (fun x => Z x y))
    (hk : Continuous k) (θ T : ℝ) :
    Measurable (fun x => bandCubeMixed s (a x) (m x) k θ T (Q x) (Z x)) := by
  let r := fun y (p : X × Bias) => entryTime 0 (a p.1 y) p.2
  have hr (y) (hy : y ∈ s) : Measurable (r y) := band_cube_entry_time (a := a) (y := y) (ha y hy)
  let f := fun y (p : X × Bias) (q : ℝ) =>
    let J := s.filter (fun z => r z p < r y p)
    let σ := (∑ z ∈ J, m p.1 z) + q
    k (-log (σ * r y p ^ θ)) / σ *
      ⟪Q p.1 y, Z p.1 y - σ⁻¹ • ((∑ z ∈ J, m p.1 z • Z p.1 z) + q • Z p.1 y)⟫
  have hq (y) (hy : y ∈ s) :
      Measurable (fun p : X × Bias => ∫ q in Ioc 0 (m p.1 y), f y p q) := by
    let J := fun p => s.filter (fun z => r z p < r y p)
    have hσ : Measurable (fun p => ∑ z ∈ J p, m p.1 z) := by
      simp only [J,sum_filter]
      exact Finset.measurable_fun_sum _ fun z hz => Measurable.ite
        (measurableSet_lt (hr z hz) (hr y hy)) ((hm z hz).comp measurable_fst) measurable_const
    have hv : Measurable (fun p => ∑ z ∈ J p, m p.1 z • Z p.1 z) := by
      simp only [J,sum_filter]
      exact Finset.measurable_fun_sum _ fun z hz => Measurable.ite
        (measurableSet_lt (hr z hz) (hr y hy))
        (((hm z hz).smul (hZ z hz)).comp measurable_fst) measurable_const
    have hf : Measurable (fun p : (X × Bias) × ℝ => f y p.1 p.2) := by
      have h : Measurable (fun p : (X × Bias) × ℝ => (∑ z ∈ J p.1, m p.1.1 z) + p.2) :=
        (hσ.comp measurable_fst).add measurable_snd
      have ht : Measurable (fun p : (X × Bias) × ℝ => r y p.1 ^ θ) :=
        ((hr y hy).comp measurable_fst).pow_const θ
      have h₀ : Measurable (fun p : (X × Bias) × ℝ => p.1.1) :=
        measurable_fst.comp measurable_fst
      have hz := (hZ y hy).comp h₀
      exact ((hk.measurable.comp (h.mul ht).log.neg).div h).mul
        (((hQ y hy).comp h₀).inner (hz.sub (h.inv.smul
          ((hv.comp measurable_fst).add (measurable_snd.smul hz)))))
    have hb : MeasurableSet {p : (X × Bias) × ℝ | p.2 ∈ Ioc 0 (m p.1.1 y)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((hm y hy).comp (measurable_fst.comp measurable_fst)))
    have hh := ((hf.indicator hb).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert hh using 1
    funext p
    exact (integral_indicator (f := f y p) (μ := volume) (s := Ioc 0 (m p.1 y)) measurableSet_Ioc).symm
  have hh : Measurable (fun p => ∑ y ∈ s with y ≠ 0 ∧ r y p < T,
      ∫ q in Ioc 0 (m p.1 y), f y p q) := by
    simp only [sum_filter]
    exact Finset.measurable_fun_sum _ fun y hy => Measurable.ite ((MeasurableSet.const _).inter
      (measurableSet_lt (hr y hy) measurable_const)) (hq y hy) measurable_const
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := biasMeasure)).measurable

end RemovableSingularityLean.Weights
