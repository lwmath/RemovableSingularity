/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPickSum
public import RemovableSingularityLean.Weights.BandPickCover
public import RemovableSingularityLean.Weights.BandNormalize
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# A Borel representative of the count with a variable normal

§6. The approximating interval masses stabilize exactly
on every finite segment. We only use the representative where the
closure has no extra intersections.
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


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

open OrderedLine

theorem band_borel {W : E3 → ℝ} (hw : Measurable W) {k : ℝ → ℝ}
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (-1) 1)
    {J : ℝ} (hJ : 0 < J) (S : Set E3) (θ L : ℝ) :
    let T := bandLength L
    ∃ F : E3 × E3 → ℝ, Measurable F ∧ ∀ x n,
      bandAtoms (closure S) x n T = bandAtoms S x n T →
      (bandAtoms S x n T).Finite → F (x,n) = bandPhi S W k θ L J x n := by
  intro T
  let g := scaledKernel k L J
  have hg : Integrable g := (continuous_scaledKernel hk L J).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc (scaledKernel_support hs hJ L))
  let f := fun (Q : Finset ℚ) (z : ((E3 × E3) × Bias) × ℝ) =>
    intervalMass ((Q.image fun q : ℚ => bandPick S T q z.1.1).filter (· ≤ T))
      (bandMass W z.1.1.1 z.1.1.2) 0 z.1.2 z.2
  have hf (Q) : Measurable (f Q) :=
    band_pick_sum measurable_fst.fst (measurable_fst.snd.subtype_val) measurable_snd hw S T Q
  let σ := fun z => liminf (fun Q => f Q z) atTop
  have hσ : Measurable σ := Measurable.liminf' hf atTop_countable_basis (fun _ => to_countable _)
  let H := fun z => (cumulative g (-log (σ z * z.2 ^ θ)) - 1) / z.2
  have hH : Measurable H := (((continuous_cumulative hg).measurable.comp
    (hσ.mul (measurable_snd.pow_const θ)).log.neg).sub measurable_const).div measurable_snd
  let G := fun p => ∫ t in Ioc 0 T, H (p,t)
  have hG : StronglyMeasurable G := hH.stronglyMeasurable.integral_prod_right'
  refine ⟨fun p => L + θ * log T + θ * ∫ u, G (p,u) ∂biasMeasure,
    measurable_const.add (measurable_const.mul hG.integral_prod_right'.measurable),?_⟩
  intro x n he hf'
  have ha : (bandAtoms (closure S) (x,n).1 (x,n).2 T).Finite := he.symm ▸ hf'
  have hu (u : Bias) (t : ℝ) : σ (((x,n),u),t) = bandSigma S W x n T u t := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [band_pick_cover ha] with Q hQ
    have hh : bandSupport (closure S) x n T = bandSupport S x n T := by
      ext r
      rw [mem_band_support ha,mem_band_support hf',he]
    unfold f
    rw [hQ]
    change bandSigma S W x n T u t =
      intervalMass (bandSupport (closure S) x n T) (bandMass W x n) 0 u t
    rw [hh]
    rfl
  simp only [G,H,hu,bandPhi,g,T]

end RemovableSingularityLean.Weights
