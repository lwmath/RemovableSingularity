/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDeficit
public import RemovableSingularityLean.Weights.BandExponent

/-!
# The truncated logarithmic crossing formula on the surface

§6. The preceding weight need only be positive on its
own domain. All counts use one threshold for M, before specifying
the previous weights or choosing normals.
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

theorem band_crossings {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    {k : ℝ → ℝ} (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) {J α c : ℝ} (hJ : 0 < J)
    (ha : 0 < α) (hc : c < 1) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ W : E3 → ℝ, (∀ y ∈ countDomain S M δ i, 0 < W y) →
      ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let θ := bandExponent α c i
      let L := δ (i+1)*M
      let T := bandLength L
      let g := scaledKernel k L J
      let s := bandSupport S x n T
      let m := bandMass W x n
      let K := fun (u : Bias) (t : ℝ) =>
        cumulative g (-log (bandSigma S W x n T u t * t ^ θ))
      (∀ t, t ∈ s ↔ t ∈ bandAtoms S x n T) ∧
      (∀ u : Bias, ∀ t : ℝ, 0 ≤ t → W x ≤ bandSigma S W x n T u t) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ u : Bias, ∀ t ∈ Ioo 0 d, K u t = 1) ∧
      (∀ u : Bias, IntegrableOn (fun t => (K u t - 1) / t) (Ioc 0 T)) ∧
      Integrable (fun u : Bias => ∫ t in Ioc 0 T, (K u t - 1) / t) biasMeasure ∧
      bandPhi S W k θ L J x (-n) = bandPhi S W k θ L J x n ∧
      ∃ (hm : ∀ y ∈ s, 0 < m y) (hx : 0 ∈ s) (hθ : 0 < θ),
        bandPhi S W k θ L J x n =
          logAverage hm hx hθ (WithTop.coe_pos.mpr (show 0 < T from exp_pos _))
            (continuous_scaledKernel hk L J) (scaledKernel_support hsupp hJ L) := by
  filter_upwards [band_domains hs hp h hd hstep N] with M hM
  intro i hi W hw x hx n hn θ L T g s m K
  obtain ⟨h0,hf,hy⟩ := hM i hi x hx n hn
  have hm : ∀ y ∈ s, 0 < m y := fun y hys =>
    hw _ (hy y ((mem_band_support hf y).mp hys)).1
  have hx' : 0 ∈ s := (mem_band_support hf 0).mpr h0
  have hθ : 0 < θ := mul_pos ha (pow_pos (sub_pos.mpr hc) _)
  have ht : 0 < T := exp_pos _
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hsupp hJ L
  have h1 := (integral_scaledKernel hJ k L).trans hone
  obtain ⟨hsmall,hi',hj⟩ := band_deficit hm hx' hθ ht hg hg'
    (scaledKernel_nonneg hnn hJ L) h1
  refine ⟨mem_band_support hf,?_,hsmall,hi',hj,band_phi_neg hf W k θ J,
    hm,hx',hθ,(logAverage_eq_integral_cumulative hm hx' hθ ht hg hg' h1).symm⟩
  intro u t ht'
  rw [← band_mass_zero W x n]
  exact mass_le_intervalMass hm hx' u ht'

end RemovableSingularityLean.Weights
