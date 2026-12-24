/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleLocal
public import RemovableSingularityLean.Weights.BandCurlScaleLip
import RemovableSingularityLean.Weights.BandStep
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# The common field on the rescaled counting domain

§7. Use the same projected representative in both local
equations and every relatively compact Lipschitz test. The tests use
the gradients of the ambient surface of the annulus.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ} {F : E3 → E3 → ℝ} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

theorem band_curl_scale_joint (hs : embedded_surface S) (hp : proper_in S P₀)
    (hR : 0 < R) (hv : embedded_surface V)
    (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z) {Y₀ : E3 → E3} {d E : E3 → ℝ} :
    let I := countDomain S M δ (i+1)
    let W := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    (∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        higherLocalTest S O 1 d 0 (bandHeightFlux F S W) 0) →
    (∀ A ⊆ I, IsCompact A → IntegrableOn d A μ) →
    (∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
      let f := fun x => ψ x * d x
      let g := fun x => ⟪fluxIntrinsicTensor F S x (W x),gapBaseGradient S ψ x⟫
      IntegrableOn f I μ ∧ IntegrableOn g I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, g x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x) →
    (∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
      (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
        (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
      IntegrableOn b (S ∩ O) μ ∧ higherLocalTest S O 1 b 0 (bandCurlFlux n W) 0 ∧
      ∀ᵐ x ∂(μ).restrict (S ∩ O), E x = |b x|) →
    let D := V ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Y := fun y : E3 => R • W (R • y)
    let d' := fun y : E3 => R^2 * d (R • y)
    MeasurableSet D ∧ (∀ y ∈ D, ∀ᶠ z in 𝓝[V] y, z ∈ D) ∧
    (∀ y ∈ V, let n := gapBaseNormal V y y
      Y y = ‖y‖⁻¹ • svProj n (Y₀ (R • y)) ∧ ⟪n,Y y⟫ = 0) ∧
    (∀ c ∈ D, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ c ∈ O ∧ V ∩ O ⊆ D ∧
      (∀ y ∈ V ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal V y y = m y ∨ gapBaseNormal V y y = -m y)) ∧
      IntegrableOn d' (V ∩ O) μ ∧ IntegrableOn b (V ∩ O) μ ∧
      higherLocalTest V O 1 d' 0 (bandHeightFlux J V Y) 0 ∧
      higherLocalTest V O 1 b 0 (bandCurlFlux m Y) 0 ∧
      ∀ᵐ y ∂(μ).restrict (V ∩ O), R^2 * E (R • y) = |b y|) ∧
    ∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let f := fun y => ψ y * d' y
      let g := fun y => ⟪fluxIntrinsicTensor J V y (Y y),gapBaseGradient V ψ y⟫
      IntegrableOn f D μ ∧ IntegrableOn g D μ ∧ (∫ y in D, f y ∂μ) = (∫ y in D, g y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ V y := by
  intro I W hd hi ht hE D J Y d'
  have hm : MeasurableSet I := count_domain_measurable hs hp M δ (i+1)
  have hu (x) (hx : x ∈ I) : ∀ᶠ z in 𝓝[S] x, z ∈ I := by
    obtain ⟨O,ho,hxo,hs',_⟩ := hd _ hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxo)]
      with z hz hz' using hs' ⟨hz,hz'⟩
  have h := band_curl_scale_local hs hp hR hv hh hd hi hE
  refine ⟨(measurableSet_gap_surface hv).inter (hm.preimage (continuous_id.const_smul R).measurable),
    ?_,band_curl_scale_projection hs hR hv Y₀,h,band_curl_scale_lip (I := I) (Y := W) hs hR hv
      (fun _ hx => hx.1.1) hm hu hh ht⟩
  intro y hy
  obtain ⟨_,O,_,ho,hyo,hsub,_⟩ := h _ hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hyo)]
    with z hz hz' using hsub ⟨hz,hz'⟩

end RemovableSingularityLean.Weights
