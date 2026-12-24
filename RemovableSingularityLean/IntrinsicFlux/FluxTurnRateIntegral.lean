/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRate
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegralMeasurable
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftOnSupport

/-!
# The continuous defect integral along the partial translation

§5. Every available translation ends in the
strict part of a fan. Restricting the rate to these images
therefore preserves the integral at every starting point.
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

theorem flux_turn_rate_integral {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ν : E3 → E3}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let h := (fluxTurnInterior S P V d k A).indicator (fluxTurnRate S s)
    fluxShiftIntegral F s (fluxTurnRate S s) = fluxShiftIntegral F s h ∧
      AEMeasurable (fluxShiftIntegral F s (fluxTurnRate S s))
        ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
  intro F s h
  have hm := (flux_shift_maps hsel ha hb).1
  have he : fluxShiftIntegral F s (fluxTurnRate S s) = fluxShiftIntegral F s h := by
    funext x
    apply flux_shift_integral_congr hm
    rintro t y ⟨_,r,_,p,i,j,u,v,hp,_,rfl⟩
    obtain ⟨hpos,hx,_⟩ := (((ha.2 j.1).2 r).2.2.1 j.2).2.2 v hp.2.2.2.2.2.1
    have him := (flux_level_chart hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
      j.1.property (ha.1.1 j.1).1 (a j.1) (ha.1.1 j.1).2.1).2.2
    symm
    apply indicator_of_mem
    refine mem_iUnion.mpr ⟨j.1,?_⟩
    rw [← him]
    exact ⟨(r,v + a j.1 r (b j r)),hpos,hx.symm⟩
  refine ⟨he,?_⟩
  rw [he]
  exact flux_shift_integral_measurable (flux_shift_radius_measurable hs hsel.1 d k) hm
    (flux_turn_rate_measurable hs hproper ho hd hd' hk hK hsel hG hsmall hGauss)

end RemovableSingularityLean.IntrinsicFlux
