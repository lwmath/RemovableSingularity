/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleSupport
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Weights.BandCubeFrameGerm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Relative Lipschitz tests on an annulus

§7. The actual field in annulus units is the physical
field multiplied by the dilation. Both derivative factors then cancel
the area multiplier, without an extra boundary contribution.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ} {I : Set E3} {F : E3 → E3 → ℝ} {Y : E3 → E3}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)

theorem band_curl_scale_projection (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) (Y₀ : E3 → E3) :
    let W := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    let Z := fun y : E3 => R • W (R • y)
    ∀ y ∈ V, let n := gapBaseNormal V y y
      Z y = ‖y‖⁻¹ • svProj n (Y₀ (R • y)) ∧ ⟪n,Z y⟫ = 0 := by
  intro W Z y hy n
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hv hy
  have hp := band_cube_proj_sign (band_curl_scale_gradient hs hR hv hy).1
  have he : Z y = ‖y‖⁻¹ • svProj n (Y₀ (R • y)) := by
    change R • (‖R • y‖⁻¹ • _) = ‖y‖⁻¹ • svProj (gapBaseNormal V y y) _
    rw [hp,norm_smul,Real.norm_of_nonneg hR.le,mul_inv,← smul_smul,smul_inv_smul₀ hR.ne']
  refine ⟨he,?_⟩
  rw [he,real_inner_smul_right]
  change ‖y‖⁻¹ * ⟪n,Y₀ (R • y) - ⟪n,Y₀ (R • y)⟫ • n⟫ = 0
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,
    mul_one,sub_self,mul_zero]

theorem band_curl_scale_lip (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) (hI : I ⊆ S) (hm : MeasurableSet I)
    (hu : ∀ x ∈ I, ∀ᶠ z in 𝓝[S] x, z ∈ I)
    (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z) {d : E3 → ℝ}
    (ht : ∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
      let f := fun x => ψ x * d x
      let g := fun x => ⟪fluxIntrinsicTensor F S x (Y x),gapBaseGradient S ψ x⟫
      IntegrableOn f I μ ∧ IntegrableOn g I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, g x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x) :
    let D := V ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Z := fun y : E3 => R • Y (R • y)
    let d' := fun y : E3 => R^2 * d (R • y)
    ∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let f := fun y => ψ y * d' y
      let g := fun y => ⟪fluxIntrinsicTensor J V y (Z y),gapBaseGradient V ψ y⟫
      IntegrableOn f D μ ∧ IntegrableOn g D μ ∧ (∫ y in D, f y ∂μ) = (∫ y in D, g y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ V y := by
  intro D J Z d' ψ hl hk f g
  obtain ⟨v,hvL,hvk,hvψ,hz⟩ := band_curl_scale_support (ψ := ψ) hR hI hu hl hk
  obtain ⟨hi,hj,he,hd⟩ := ht v hvL hvk
  have hX : MapsTo X D I := fun _ h => h.2
  have hD : MeasurableSet D :=
    (measurableSet_gap_surface hv).inter (hm.preimage (continuous_id.const_smul R).measurable)
  have heq (y) (hy : y ∈ V) : ψ =ᶠ[𝓝[V] y] (fun z => v (R • z)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz' using (hvψ z hz').symm
  have ha := band_curl_scale_ae hR hX hd
  obtain ⟨hif,hf⟩ := band_curl_scale_change hR hX hm (g := f) hi
    (fun x hx hn => by rw [(hz x hx hn).1,zero_mul]) (by
      filter_upwards [ae_restrict_mem hD] with y hy
      unfold f d'
      rw [hvψ _ hy.1]
      ring)
  obtain ⟨hig,hg⟩ := band_curl_scale_change hR hX hm (g := g) hj
    (fun x hx hn => by rw [(hz x hx hn).2,inner_zero_right]) (by
      filter_upwards [ae_restrict_mem hD,ha] with y hy hyv
      obtain ⟨hgrad,hP⟩ := (band_curl_scale_gradient hs hR hv hy.1).2
      have hG : gapBaseGradient V ψ y = R • gapBaseGradient S v (R • y) := by
        refine Eq.trans ?_ (hgrad v hyv)
        simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,
          (heq y hy.1).fderivWithin_eq_of_mem hy.1]
      have hT : fluxIntrinsicTensor J V y = fluxIntrinsicTensor F S (R • y) := (hP F (hh _)).2
      have hZ : fluxIntrinsicTensor J V y (Z y) = R • fluxIntrinsicTensor F S (R • y) (Y (R • y)) := by
        rw [hT]
        simp only [Z,fluxIntrinsicTensor,fluxTensor,map_smul]
      unfold g
      rw [hZ,hG,real_inner_smul_left,real_inner_smul_right]
      ring)
  refine ⟨hif,hig,hf.trans (he.trans hg.symm),?_⟩
  filter_upwards [ae_restrict_mem hD,ha] with y hy hyv
  have hx : DifferentiableWithinAt ℝ (fun z => v (R • z)) V y :=
    hyv.comp y (differentiableAt_id.const_smul R).differentiableWithinAt (fun _ h => h.1)
  exact hx.congr (fun z hz' => (hvψ z hz').symm) (hvψ y hy.1).symm

end RemovableSingularityLean.Weights
