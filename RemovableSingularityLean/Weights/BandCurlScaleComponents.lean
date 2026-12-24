/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleArea
public import RemovableSingularityLean.Weights.BandCurlScaleApprox
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.RemovalCriteria.WhiteData
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scalar approximations for both fields on the scaled annulus

§7. In a neighborhood of each point one local normal
gives a smooth coefficient in the ambient space for every component
of the flux. Evenness of the vertical Hessian makes this coefficient
independent of the choice of sign on the surface.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ} {I : Set E3} {F : E3 → E3 → ℝ} {W : E3 → E3}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)


theorem band_curl_scale_components (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V)
    (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z)
    (hF : ∀ x ∈ S, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) :
    let U := V ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Y := fun y : E3 => R • W (R • y)
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor J V y (Y y)
    ∀ c ∈ U,
    (∀ {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ},
      ContDiffAt ℝ 1 A (R • c) → (∀ᶠ z in 𝓝[U] c, f z = A (R • z) (W (R • z))) →
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ f atTop (U ∩ O) ∧ MemLp G 2 ((μ).restrict (U ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U ∩ O))) atTop (𝓝 0)) →
    ∀ B : E3 → E3, B = Y ∨ B = Z → ∀ v : E3,
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ (fun z => ⟪B z,v⟫) atTop (U ∩ O) ∧
          MemLp G 2 ((μ).restrict (U ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U ∩ O))) atTop (𝓝 0) := by
  intro U J Y Z c hc h B hB v
  rcases hB with rfl | rfl
  · apply h (A := fun _ => R • toDual ℝ E3 v) contDiffAt_const
    filter_upwards with z
    rw [real_inner_smul_left,real_inner_comm]
    rfl
  obtain ⟨f,O,hO,_,hc',hn,hf⟩ := exists_gap_local_normal hs hc.1.1
  let n := gapLocalNormal f
  let P := fun x => joP F (x,n x)
  have hc₀ : ContDiffAt ℝ 1 P (R • c) :=
    (RemovalCriteria.white_coefficients_smooth
      (hF _ hc.1.1 _ (hn _ (mem_of_mem_nhds hO)))).fst.comp
      (f := fun z => (z,n z)) _ (contDiffAt_id.prodMk (hc'.contDiffAt hO))
  let A := fun x => (svAreaFactor * R) • P x v
  apply h (A := A) ((contDiffAt_const (c := svAreaFactor * R)).smul
    (hc₀.clm_apply (contDiffAt_const (c := v))))
  have ht : Tendsto X (𝓝[U] c) (𝓝 (R • c)) := (continuous_id.const_smul R).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,ht hO] with z hz hz'
  let x := R • z
  have hx : x ∈ S := hz.1.1
  have hn' : ‖n x‖ = 1 := hn _ hz'
  have he : fluxIntrinsicTensor J V z = fluxIntrinsicTensor F S x :=
    ((band_curl_scale_gradient hs hR hv hz.1).2.2 F (hh _)).2
  change ⟪svAreaFactor • fluxIntrinsicTensor J V z (R • W x),v⟫ = A x (W x)
  rw [real_inner_smul_left,he,flux_intrinsic_tensor_eq hs hx (hf x ⟨hx,hz'⟩).1 (hh x),
    fluxTensor,toDual_symm_apply]
  change svAreaFactor * joP F (x,n x) (R • W x) v =
    ((svAreaFactor * R) • joP F (x,n x) v) (W x)
  rw [joP_symmetric (hF _ hx _ hn'),map_smul,smul_eq_mul,smul_apply,
    smul_eq_mul,mul_assoc]

end RemovableSingularityLean.Weights
