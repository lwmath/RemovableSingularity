/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxArcHalf
public import RemovableSingularityLean.IntrinsicFlux.FluxArcFTC
public import RemovableSingularityLean.IntrinsicFlux.FluxArcClosed
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus

/-!
# Normal increments along a closed subarc

§5. The derivative in the interior is the actual
shape operator on the oriented unit velocity. Continuous curvature
controls the integral through the endpoints.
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

/-- The oriented normal derivative in the angular integrand. -/
@[expose] noncomputable def fluxNormalSpeed (S : Set E3) (ν : E3 → E3)
    (s : E3 → ℝ) (x : E3) : E3 :=
  svShape S ν x (tubeCross (ν x) (fluxDirection S s x))

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_normal_integral {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (r : ℝ) (i : ↥(fluxContributing S P V d k) × ℕ) (hl : 0 < L i r)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L i r) :
    let γ := fun t => g i (r,t)
    let w := fluxNormalSpeed S ν (fluxRadius S P d k)
    IntegrableOn (w ∘ γ) (Ioc u v) ∧
      (∫ t in Ioc u v, w (γ t)) = ν (γ v) - ν (γ u) := by
  intro γ w
  have hh := flux_arc_half hs hd' hK hν hsel ha r i hl
  obtain ⟨hg,hL,_⟩ := flux_arc_closed hsel ha r i hl
  have ht : Icc u v ⊆ Icc 0 (L i r) := Icc_subset_Icc hu hv
  have hc : ContinuousOn γ (Icc u v) := hL.continuousOn.mono ht
  have hm : MapsTo γ (Icc u v) S := fun t h => hg t (ht h)
  have hn : ContinuousOn (ν ∘ γ) (Icc u v) :=
    fun t h => (hν _ (hh t (ht h))).1.comp (f := γ) (hc t h) hm
  refine flux_arc_ftc (V := w ∘ γ) huv hn ((continuousOn_gapBaseCurvature hs).comp hc hm) ?_
  intro t h
  have hi : t ∈ Ioo 0 (L i r) := ⟨hu.trans_lt h.1,h.2.trans_le hv⟩
  have he : ∀ᶠ z in 𝓝 t, γ z ∈ S :=
    (isOpen_Ioo.eventually_mem hi).mono fun z hz => hg z (Ioo_subset_Icc_self hz)
  obtain ⟨_,_,_,_,_,hd,hunit⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 t hi
  obtain ⟨hd',hb⟩ := flux_arc_normal hs hd he (hν _ (hh t (Ioo_subset_Icc_self hi)))
  rw [hunit,mul_one] at hb
  exact ⟨hd',hb⟩

end RemovableSingularityLean.IntrinsicFlux
