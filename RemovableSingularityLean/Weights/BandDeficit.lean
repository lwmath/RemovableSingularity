/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPhi
import RemovableSingularityLean.OrderedLine.PerturbTranslation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrability at the lower end of the count

§6. The whole deficit vanishes on an initial interval
independent of the bias. Its right endpoint is controlled by the
total mass of the normal segment.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open OrderedLine MeasureTheory

theorem band_deficit {s : Finset ℝ} {m g : ℝ → ℝ} {θ L J T : ℝ}
    (hm : ∀ y ∈ s, 0 < m y) (hx : 0 ∈ s) (hθ : 0 < θ) (hT : 0 < T)
    (hg : Continuous g) (hs : Function.support g ⊆ Icc (L-J) (L+J))
    (hp : ∀ v, 0 ≤ g v) (hone : ∫ v, g v = 1) :
    let K := fun (u : Bias) (t : ℝ) =>
      cumulative g (-log (intervalMass s m 0 u t * t ^ θ))
    (∃ d : ℝ, 0 < d ∧ ∀ u : Bias, ∀ t ∈ Ioo 0 d, K u t = 1) ∧
    (∀ u : Bias, IntegrableOn (fun t => (K u t - 1) / t) (Ioc 0 T)) ∧
    Integrable (fun u : Bias => ∫ t in Ioc 0 T, (K u t - 1) / t) biasMeasure := by
  intro K
  let M := ∑ y ∈ s, m y
  let d := (exp (-(L+J)) / M) ^ θ⁻¹
  have hM : 0 < M := (hm 0 hx).trans_le (Finset.single_le_sum (fun y hy => (hm y hy).le) hx)
  have hd : 0 < d := rpow_pos_of_pos (div_pos (exp_pos _) hM) _
  have hi : Integrable g := hg.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc hs)
  have hk (u : Bias) (t : ℝ) (ht : t ∈ Ioo 0 d) : K u t = 1 := by
    have hu := ht.2.trans_le (firstCrossing_bounds hm hx hθ u (L+J) le_rfl).1
    have hw := lt_of_not_ge (mt (firstCrossing_le_iff_neg_log_le hm hx hθ u
      (L+J) ht.1).mpr hu.not_ge)
    unfold K cumulative
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hone
    intro v hv
    by_contra hv'
    exact hv ((hs hv').2.trans hw.le)
  refine ⟨⟨d,hd,hk⟩,?_,?_⟩
  · intro u
    have hme : Measurable (K u) :=
      (monotone_cumulative hi hp).measurable.comp
        (((monotone_intervalMass hm 0 u).measurable.mul
          (measurable_id.pow_const θ)).log.neg)
    refine (integrable_const (μ := volume.restrict (Ioc 0 T)) (1 / d)).mono'
      ((hme.sub measurable_const).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases lt_or_ge t d with h|h
    · simp [hk u t ⟨ht.1,h⟩,hd.le]
    have hn : 0 ≤ K u t := integral_nonneg hp
    have hu : K u t ≤ 1 := (setIntegral_le_integral hi (Eventually.of_forall hp)).trans hone.le
    rw [norm_div,Real.norm_of_nonneg ht.1.le,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu)]
    exact div_le_div₀ zero_le_one (by linarith only [hn]) hd h
  · have hh : Integrable (fun u : Bias =>
        ∫ v, g v * log (min (firstCrossing hm hx hθ u v) T)) biasMeasure :=
      (integrable_log_firstCrossing hm hx hθ (WithTop.coe_pos.mpr hT) hg hs).integral_prod_left
    unfold K
    simp_rw [integral_cumulative_sub_one hm hx hθ _ hT hg hs hone]
    exact hh.sub (integrable_const _)

end RemovableSingularityLean.Weights
