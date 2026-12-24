/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceEquation
public import RemovableSingularityLean.LocalGeometry.LogGapImage
public import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Returning the equation to the surface measure

For §2, test on a patch with functions supported in a compact
part of its image. The affine inverse makes the support compact in the
parameter domain. The area formula transports both integrability and the
value of the integral.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {p : Space}
  {Q : Space →L[ℝ] Plane} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {d : Space → Space} {A : Plane → Shape}
  {G : Space × Space → ℝ} {ψ : Space → ℝ}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))
local notation "H" => (fun x => ‖d (X x)‖)
local notation "R" => (fun x => gapRaise (ContinuousLinearEquiv.symm (e x)))
local notation "F" => gapFrameDensity G X N i A
local notation "W" => gapTestJet R H

/-- Compact relative support of the pullback. -/
theorem gap_pullback_support {k : Set Space} (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hk : IsCompact k) (hks : k ⊆ X '' s) (hψ : ∀ y ∈ X '' s, ψ y ≠ 0 → y ∈ k) :
    HasCompactSupport (s.domRestrict (ψ ∘ X)) := by
  let D := (fun z => Q (z - p)) '' k
  have hd : IsCompact D := hk.image (Q.continuous.comp (continuous_id.sub continuous_const))
  have hds : D ⊆ s := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hks hz
    change Q (X x - p) ∈ s
    rwa [hQ x hx]
  have hcd : IsCompact ((Subtype.val : s → Plane) ⁻¹' D) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hd
    · exact fun x hx => ⟨⟨x, hds hx⟩, rfl⟩
  apply HasCompactSupport.of_support_subset_isCompact hcd
  intro x hx
  exact ⟨X x, hψ _ (mem_image_of_mem _ x.property) hx, hQ _ x.property⟩

/-- On one open image the weak equation holds for any compactly
supported Lipschitz surface test, with the original area normalization. -/
theorem integral_gapSurfaceVariation
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hh : ContDiffOn ℝ 1 H s)
    (hL : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (F x) (t • W x))
    (hc : ContDiffOn ℝ 2 X s) (hinj : InjOn X s) {K : ℝ≥0} (hl : LipschitzOnWith K X s)
    (hweak : ∀ f : Plane → ℝ, HasCompactSupport (s.domRestrict f) → (∃ J, LipschitzOnWith J f s) →
      let V := gapWeakIntegrand R (fun y => gapP (F y) (W y)) (fun y => gapB (F y) (W y))
        (fun y => gapC (F y) (W y)) H f
      IntegrableOn V s (gapParamArea X) ∧ (∫ x in s, V x ∂gapParamArea X) = 0)
    {r : ℝ≥0} (hψ : LipschitzOnWith r ψ S) {k : Set Space}
    (hk : IsCompact k) (hks : k ⊆ X '' s) (hψk : ∀ y ∈ S, ψ y ≠ 0 → y ∈ k) :
    let V := fun y => gapSurfaceVariation G S d y (gapSurfaceJet S d ψ y)
    IntegrableOn V (X '' s) (surfaceMeasure Space) ∧
      (∫ y in X '' s, V y ∂surfaceMeasure Space) = 0 := by
  intro V
  have hi' (x) (hx : x ∈ s) : Function.Injective (fderiv ℝ X x) := by
    rw [(hdX x hx).fderiv]
    exact (i x).injective.comp (e x).injective
  have hsupp := gap_pullback_support (ψ := ψ) hQ hk hks
    (fun y hy => hψk y (hX.image_subset hy))
  have hψ' := hψ.comp hl hX
  obtain ⟨hI, heq⟩ := hweak (ψ ∘ X) hsupp ⟨_, hψ'⟩
  have hdiff := (hψ'.ae_differentiableWithinAt_of_mem (μ := volume)).filter_mono
    (gapParamArea_ac X s).ae_le
  have hv : V ∘ X =ᵐ[(gapParamArea X).restrict s]
      gapWeakIntegrand R (fun y => gapP (F y) (W y)) (fun y => gapB (F y) (W y))
        (fun y => gapC (F y) (W y)) H (ψ ∘ X) := by
    filter_upwards [ae_restrict_mem hs.measurableSet, hdiff] with x hx hd
    exact gapSurfaceVariation_chart hs hX hQ hcov hdX hn hi hdn hh hL hx
      ((hd hx).differentiableAt (hs.mem_nhds hx))
  rw [integrableOn_gap_image_iff hs hinj hc hi', integral_gap_image hs hinj hc hi']
  exact ⟨hI.congr_fun_ae hv.symm, (integral_congr_ae hv).trans heq⟩

end RemovableSingularityLean.LocalGeometry
