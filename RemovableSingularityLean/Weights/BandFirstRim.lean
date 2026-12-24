/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRimCost
public import RemovableSingularityLean.Weights.BandRimLimits
public import RemovableSingularityLean.Weights.BandFirstWeight
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# Vanishing of the first transition integral

§6. Use the actual first normalized weight and the
initial inverse moment on the same sequence. The bound holds on
every measurable piece below a fixed multiple of the cutoff in
the defining domain, including the boundary of the core.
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

theorem band_first_rim {S : Set E3} {α : ℝ} (hs : embedded_surface S)
    (hp : proper_in S P₀) (h : bandNeighbors S) (hstart : bandStart S α)
    (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ {c H τ : ℝ}, 0 ≤ c → c < (1/1000) * η₀ / 8 → 0 < H → 0 < τ →
      ∀ᶠ q in atTop,
        let M := initialScale (j q)
        let W := initialWeight S α ε M
        let L := δ 1*M
        let Φ := countPhi S W k α L J
        let A := countDomain S M δ 1
        let R := countCore S M δ 1
        let V := countWeight R W Φ c
        let f := fun x => V x * relativeCurvatureRadius S x ^ (-2 : ℝ)
        (∫ x in R, V x ∂radialMeasure) = 1 ∧
        ∀ U : Set E3, MeasurableSet U → U ⊆ A →
          (∀ x ∈ U, relativeCurvatureRadius S x ≤ H * bandCutoff L) →
          IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ := by
  obtain ⟨η,K,C,hη,hη',hK,hC,j,hj,ht,hinit,hweight⟩ :=
    band_first_weight hs hp h hstart ha ha'
  refine ⟨η,hη,hη',j,hj,ht,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep c H τ hc hc' hH hτ
  have hm := initial_scale_top.comp hj.tendsto_atTop
  have herr := (band_base_error hε.1 (hd 1) K).2
  have hlim : Tendsto (fun M => C ^ c / (1 - bandBaseError K ε (δ 1) M) * H ^ η *
      (exp (c * (δ 1*M)) * bandCutoff (δ 1*M) ^ η) * K) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using
      ((((herr.const_mul (C ^ c)).mul_const (H ^ η)).mul
        (band_rim_limit (hd 1) hη hc')).mul_const K)
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hweight hk hk' hnn hone he hJ hε hd hstep,
    hm.eventually (hlim.eventually (gt_mem_nhds hτ))] with q hq hq' htau
  intro M W L Φ A R V f
  obtain ⟨_,_,_,_,_,hw,hg,hbound,_⟩ := hq
  obtain ⟨he',_,_,hh⟩ := hq'
  obtain ⟨_,_,hvm,_,hv,hv'⟩ := hh c hc
  refine ⟨hv,?_⟩
  intro U hu hsub hU
  have hu' : U ⊆ S ∩ initialBand M 0 :=
    fun x hx => ⟨(hsub hx).1.1,count_band_subset _ _ (hsub hx).1.2⟩
  let D := C ^ c / (1 - bandBaseError K ε (δ 1) M)
  have hD : 0 ≤ D := div_nonneg (rpow_nonneg (zero_le_one.trans hC) _) (sub_pos.mpr he').le
  obtain ⟨hi,hb⟩ := band_rim_cost (A := A) hs hp hD hH hη (fun _ hx => hx.1.1) hu hsub hvm
    (fun x hx => ⟨(hv' x (hsub hx)).1.le,(hv' x (hsub hx)).2,
      (hw x (hu' hx).1).1.le,hU x hx⟩) (hg.mono_set hu') (L := L) (c := c) (W := W)
  have hn : 0 ≤ᵐ[radialMeasure.restrict (S ∩ initialBand M 0)]
      fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η)) := by
    filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter
      (initial_band_measurable M 0))] with x hx
    exact mul_nonneg (hw x hx.1).1.le (rpow_nonneg
      (div_nonneg ENNReal.toReal_nonneg (norm_nonneg x)) _)
  have hl : 0 < bandCutoff L := exp_pos _
  refine ⟨hi,hb.trans_lt (lt_of_le_of_lt ?_ htau)⟩
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hg hn
    (Eventually.of_forall fun _ h => hu' h)).trans hbound) (by positivity)

end RemovableSingularityLean.Weights
