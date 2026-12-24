/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPatch
public import RemovableSingularityLean.OneSidedCurvature.MassStationary
import RemovableSingularityLean.IntrinsicFlux.FluxPatchModulus
import RemovableSingularityLean.IntrinsicFlux.FluxPatchCoefficients
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch

/-!
# A common curvature window for the translated and rescaled patches

§5. The scaled integrands share a coefficient bound on
the half ball. Choose the graph modulus, then the intrinsic radius,
before choosing any translated integrand or stationary surface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped ENNReal RealInnerProductSpace

local notation "U" => ball (0 : E3) 1

/-- Only the geometry of the surface enters the cell construction. -/
@[expose] def FluxPatchStationary (F : E3 → E3 → ℝ) (S : Set E3) : Prop :=
  ∃ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 ∧
    massStationary (fun y : E3 => F (c + τ • y)) S

theorem flux_patch_core {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 8 ∧
      ∀ {S K : Set E3} {p : E3},
        let Q := gapBaseCurvature S p
        embedded_surface S → FluxPatchStationary F S → p ∈ S → ‖p‖ < 1 / 4 → 4 < Q →
        IsCompact K → K ⊆ S →
        (∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * Q)) →
          x ∈ K ∧ gapBaseCurvature S x ≤ 2 * Q) →
        ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (a / Q) →
          Q / 2 ≤ gapBaseCurvature S x := by
  obtain ⟨M,hM,hpatch⟩ := flux_patch_coefficients hf
  obtain ⟨C,_,hmod⟩ := flux_patch_modulus hl hM
  obtain ⟨a,ha,ha',hcore⟩ := mass_core_of_modulus C
  refine ⟨a,ha,ha',?_⟩
  intro S K p Q hs hsurf hp hp' hQ hK hKS hball
  obtain ⟨c,τ,hc,hstat⟩ := hsurf
  let G := fun y : E3 => F (c + τ • y)
  obtain ⟨hb',hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell hc
  obtain ⟨hsize,hlip⟩ := hpatch hc
  have hm := @hmod G hh' hf' hsize hlip hell'
  exact @hcore G l hl hb' hh' hf' hm S K p hs hstat hp hp' hQ hK hKS hball

end RemovableSingularityLean.IntrinsicFlux
