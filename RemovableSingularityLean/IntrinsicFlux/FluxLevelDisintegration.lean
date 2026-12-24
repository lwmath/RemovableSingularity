/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelCover
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelChart
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnOrientation
import Mathlib.Tactic.Choose

/-!
# Area disintegration in oriented arclength

§5. A single family of disjoint measurable charts
works simultaneously for all buffered exterior weights.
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

/-- Arclength charts chosen before the weight, with the original fan labels. -/
@[expose] def FluxLevelCharts (S V P : Set E3) (d k : ℝ) (ν : E3 → E3)
    (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ)
    (ε : fluxContributing S P V d k → ℝ)
    (a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ) : Prop :=
  let Z := fluxContributing S P V d k
  let s := fluxRadius S P d k
  let l := fun p : Z => k * cappedRadius S d p / 20
  let I := fun p : Z => fluxLevelDomain (a p) (ε p) (l p) (T p)
  let g := fun p : Z => fluxLevelPoint (A p) (a p) (ε p) (l p)
  let B := fun p => {z : Q | z.2 ∈ I p z.1}
  let X := fun p (z : Q) => g p z.1 z.2
  (∀ p : Z, (ε p = 1 ∨ ε p = -1) ∧ (∀ r u : ℝ, a p r u = if r-l p ∈ Ioo 0 (2*d)
    then ∫ t in (0:ℝ)..u, fluxPolarDensity (A p) (r-l p, ε p*t) else u) ∧
    ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      D (fun z => (A p z).1) q (0,1) =
        (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (A p q).1) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q) ∧
  (∀ p, MeasurableSet (B p) ∧ MeasurableEmbedding ((B p).domRestrict (X p))) ∧
  (∀ p q, p ≠ q → Disjoint (X p '' B p) (X q '' B q)) ∧
  (∀ x ∈ fluxOmega S P d k, x ∉ fluxInterface S s → closedBall x (13/4*d) ⊆ V →
    ∃ p, x ∈ X p '' B p) ∧
  (∀ p r, MeasurableSet (I p r) ∧ ∀ u ∈ I p r,
    let x := g p r u
    let v := tubeCross (ν x) (fluxDirection S s x)
    x ∈ fluxOmega S P d k ∧ s x = r ∧ x ∉ fluxInterface S s ∧
      HasDerivAt (g p r) v u ∧ ‖v‖ = 1) ∧
  ∀ w : E3 → ℝ≥0∞, (∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
    AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k)) →
    let W := fun p r => ∫⁻ u in I p r, w (g p r u)
    (∀ p, AEMeasurable (W p) volume) ∧
    (∫⁻ x in fluxOmega S P d k, w x ∂surfaceMeasure E3) =
      E svAreaFactor * ∫⁻ r, ∑' p : Z, W p r

theorem flux_level_disintegration {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) :
    ∃ ε a, FluxLevelCharts S V P d k ν A T ε a := by
  let Z := fluxContributing S P V d k
  let l := fun p : Z => k * cappedRadius S d p / 20
  choose ε hε hor using fun p : Z => flux_turn_orientation hs hproper ho hd hd' hK hsel
    p.property hν hG hsmall hGauss
  have he (p : Z) (q : Q) (hq : q.1 ∈ Ioo 0 (2*d)) :
      D (fun z => (A p z).1) q (0,1) =
        (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (A p q).1) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q := ⟨(hor p q hq).2.1,(hor p q hq).2.2.2⟩
  choose a ha hg using fun p : Z => flux_level_coordinates hs hproper ho hd hk hsel
    p.property (ν := ν) (hε p) (he p)
  have hc (p : Z) := flux_level_chart hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
    p.property (hε p) (a p) (ha p)
  obtain ⟨hdj,hcov⟩ := flux_level_cover hs hproper ho hd hk hsel
  refine ⟨ε,a,fun p => ⟨hε p,ha p,he p⟩,fun p => ⟨(hc p).1,(hc p).2.1⟩,?_,?_,
    fun p r => ⟨(hg p r).1,(hg p r).2.2⟩,?_⟩
  · intro p q hpq
    rw [(hc p).2.2,(hc q).2.2]
    exact hdj p q hpq
  · intro x hx hn hb
    obtain ⟨p,hp⟩ := hcov x hx hn hb
    exact ⟨p,by rw [(hc p).2.2]; exact hp⟩
  intro w hbuf hw W
  have hW : W = fun (p : Z) r => fluxLevelIntegral (A p) (T p) (l p) w r :=
    funext fun p => funext fun r => (hg p r).2.1 w
  rw [hW]
  exact flux_level_area hs hproper ho hd hd' hk hK hsel hG hsmall hGauss hbuf hw

end RemovableSingularityLean.IntrinsicFlux
