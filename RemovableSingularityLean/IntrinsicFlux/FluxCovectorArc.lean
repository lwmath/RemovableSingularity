/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCovectorFTC
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftVariation
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus

/-!
# Variation of the angular covector on the actual arcs

§5. Keep the evaluation vector fixed along the
arc. The derivative bound is used only on the unit normal bundle
over the half ball, as supplied by the scaled construction.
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

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_covector_arc {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {β : E3 × E3 → Cov} {L₀ : ℝ} (hL : 0 ≤ L₀) (hβ : ContDiff ℝ ∞ β)
    (hD : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀) (z : E3) (r : ℝ) :
    FluxArcBound L g (fun x => β (x,ν x) z)
      (fun x => E (L₀ * ‖z‖) * E (1 + gapBaseCurvature S x)) r := by
  intro i hl u v hu huv hv
  let γ := fun t => g i (r,t)
  have hh := flux_arc_half hs hd' hK hν hsel ha r i hl
  obtain ⟨hg,hLip,_⟩ := flux_arc_closed hsel ha r i hl
  have ht : Icc u v ⊆ Icc 0 (L i r) := Icc_subset_Icc hu hv
  have hc : ContinuousOn γ (Icc u v) := hLip.continuousOn.mono ht
  have hm : MapsTo γ (Icc u v) S := fun t h => hg t (ht h)
  have hn : ContinuousOn (ν ∘ γ) (Icc u v) :=
    fun t h => (hν _ (hh t (ht h))).1.comp (f := γ) (hc t h) hm
  refine flux_covector_ftc huv hL hβ hc hn ((continuousOn_gapBaseCurvature hs).comp hc hm) ?_ z
  intro t h
  have hi : t ∈ Ioo 0 (L i r) := ⟨hu.trans_lt h.1,h.2.trans_le hv⟩
  have he : ∀ᶠ z in 𝓝 t, γ z ∈ S :=
    (isOpen_Ioo.eventually_mem hi).mono fun z hz => hg z (Ioo_subset_Icc_self hz)
  obtain ⟨_,_,_,_,_,hd,hunit⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 t hi
  have hx := hh t (Ioo_subset_Icc_self hi)
  obtain ⟨hdn,hb⟩ := flux_arc_normal hs hd he (hν _ hx)
  rw [hunit,mul_one] at hb
  refine ⟨_,_,hd,hdn,hunit,hb,hD _ ⟨hx.2,?_⟩⟩
  exact mem_sphere_zero_iff_norm.mpr (((hν _ hx).2.self_of_nhdsWithin hx.1).1)

end RemovableSingularityLean.IntrinsicFlux
