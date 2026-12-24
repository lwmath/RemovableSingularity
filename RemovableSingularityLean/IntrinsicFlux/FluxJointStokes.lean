/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnStokes
public import RemovableSingularityLean.IntrinsicFlux.FluxParameterWedge
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnFubini

/-!
# The joint Stokes integral on a selected cell

§5. The half-open parameter domain retains the
first tie, while the periodic extension is used on its boundary.
Joint integrability lets us identify the iterated integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

open Metric RemovalCriteria LocalGeometry OneSidedCurvature
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "R" => cappedRadius

theorem flux_joint_stokes {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B) :
    let l := k * R S d p / 20
    let τ := fluxClosedStop (T p)
    let X := fun z => (A p z).1
    let N := ν ∘ X
    let e := fun z => fluxOrientedFrame (N z) (A p z).2
    let H₀ := fun z => B ((X z,N z),e z)
    let W := fun z => f (X z) ^ 2 • H₀ z
    let I := fluxParams S P d k p (A p)
    let G := fluxTraceDifference W N l τ
    IntegrableOn (fluxParameterWedge W N) I ∧ IntervalIntegrable G volume (-π) π ∧
      (∫ q in I, fluxParameterWedge W N q) = ∫ θ in -π..π, G θ := by
  intro l τ X N e H₀ W I G
  obtain ⟨⟨b,_,hτ,_,L,hW,hN⟩,_,hG,he⟩ :=
    flux_turn_stokes hs hproper ho hd hd' hk hK hsel hp hν hf hB
  obtain ⟨_,hsub,hF⟩ := flux_turn_fubini hs hproper ho hd hk hsel hp
  obtain ⟨hi,h⟩ := flux_parameter_wedge hW hN
  have hi' : IntegrableOn (fluxParameterWedge W N) I := hi.mono_set (hsub b hτ)
  have he' : fluxParameterWedge W N =ᵐ[volume.restrict I]
      fun q => fluxSliceWedge W N q.1 q.2 :=
    h.filter_mono (ae_mono (Measure.restrict_mono (hsub b hτ) le_rfl))
  refine ⟨hi',hG,(integral_congr_ae he').trans ?_⟩
  exact (hF _ (hi'.congr he')).trans he


end RemovableSingularityLean.IntrinsicFlux
