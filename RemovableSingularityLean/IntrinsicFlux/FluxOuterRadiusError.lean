/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayRadius
import RemovableSingularityLean.IntrinsicFlux.FluxExteriorEnergy

/-!
# The exterior part of the corrected radius estimate

§5. The ordinary energy alone controls
the squared error on Ω. The bound holds with the same coefficient
under translations and signed contractions for fixed H, d and k.
The cutoff and the integral over the closed cores are separate.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3

theorem flux_outer_radius_error {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → 0 < d → 0 < k → K ⊆ ball (0:E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
      let s := fluxRadius S P d k
      let Ω := fluxOmega S P d k
      let Z := fun y => Real.log (fluxOuterRadius G S s y)
      let e := fluxDirection S s
      let R := fun x => fluxIntrinsicTensor G S x (gapBaseGradient S Z x) -
        (fluxRadialA G S x (e x) / s x) • e x
      let W := ∫⁻ y in S, fluxEnergy S f y ∂μ
      let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
      (∀ᵐ x ∂(surfaceMeasure E3).restrict Ω, f x ≠ 0 → DifferentiableWithinAt ℝ Z S x) ∧
        (∫⁻ x in Ω, E (f x ^ 2 * ‖R x‖ ^ 2) ∂μ) ≤ E (3*C^2) * (1 + D₀) * W := by
  obtain ⟨C,hC,h⟩ := flux_ray_radius hl hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro c τ hτ G S V K P H d k A T hs hd hk hK hsel f htest hm s Ω Z e R W D₀
  have he (p) (hp : p ∈ fluxContributing S P V d k) θ (hθ : θ ∈ Ioc (-π) π)
      t (ht : t ∈ Ioo (k * cappedRadius S d p / 20) (T p θ)) :
      let x := (A p (t,θ)).1
      DifferentiableWithinAt ℝ Z S x ∧
        ‖R x‖ ≤ C * (1 + gapBaseCurvature S x + |fluxError S s x|) := by
    have hl₀ := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1))
      (by norm_num : (0:ℝ) < 20)
    exact h c τ hτ hs hd hk hK hsel hp hθ (t := t) ⟨hl₀.trans ht.1,ht.2⟩
  refine ⟨?_,flux_exterior_energy (R := R) hs hd hk hsel htest hm
    (fun p hp θ hθ t ht => (he p hp θ hθ t ht).2)⟩
  filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1),
    flux_exterior_rays hs hd hk hsel] with x hx hcov hn
  obtain ⟨p,hp,θ,hθ,t,ht,rfl⟩ := hcov (hm x hx.1 hn)
  exact (he p hp θ hθ t ht).1
end RemovableSingularityLean.IntrinsicFlux
