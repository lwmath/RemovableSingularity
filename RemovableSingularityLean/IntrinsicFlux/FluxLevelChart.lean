/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelCoordinates
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelClock
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelArea
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable arclength charts on the exterior

§5. Coordinates are jointly measurable in the level
and the position along it, including on the half-open seam.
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

theorem flux_level_chart {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a : ℝ → ℝ ≃o ℝ) :
    let l := k * cappedRadius S d p / 20
    let B := {z : Q | z.2 ∈ fluxLevelDomain a ε l (T p) z.1}
    let g := fun z : Q => fluxLevelPoint (A p) a ε l z.1 z.2
    (∀ r u : ℝ, a r u = if r-l ∈ Ioo 0 (2*d) then
      ∫ t in (0:ℝ)..u, fluxPolarDensity (A p) (r-l, ε*t) else u) →
    MeasurableSet B ∧ MeasurableEmbedding (B.domRestrict g) ∧
      g '' B = (fun q => (A p q).1) '' massBeforeCut (fluxParams S P d k p (A p)) := by
  intro l B g ha
  let J := massBeforeCut (fluxParams S P d k p (A p))
  let X := fun q => (A p q).1
  let b := fun q : Q => (l+q.1,a (l+q.1) (ε*q.2))
  let c := fun z : Q => (z.1-l,ε * (a z.1).symm z.2)
  have he (u : ℝ) : ε * (ε * u) = u := by rcases hε with rfl|rfl <;> simp
  have hcb : Function.LeftInverse c b := fun q => by simp [c,b,he]
  have hbc : Function.LeftInverse b c := fun z => by simp [c,b,he]
  have hc : Measurable c := (measurable_fst.sub measurable_const).prodMk
    (measurable_const.mul (flux_level_clock (A p) l d ε a ha).2)
  obtain ⟨hm,_,hX,hL⟩ := flux_level_slice hs hd hk hsel hp
  have hB : B = c ⁻¹' J := by
    ext z
    change z.2 ∈ fluxLevelDomain a ε l (T p) z.1 ↔ ε * (a z.1).symm z.2 ∈
      {θ | (z.1-l,θ) ∈ J}
    rw [(hL z.1).1]
    constructor
    · rintro ⟨θ,hθ,hz⟩
      change a z.1 (ε*θ) = z.2 at hz
      rw [← hz,OrderIso.symm_apply_apply,he]
      exact hθ
    exact fun h => ⟨_,h,by simp [he]⟩
  have hmB : MeasurableSet B := hB ▸ hm.preimage hc
  have hmap : MapsTo c B J := fun _ h => show _ ∈ c ⁻¹' J from hB ▸ h
  have hi := (flux_level_patch hs hproper ho hd hd' hk hK hsel hG hsmall hGauss hp).1
  refine ⟨hmB,?_,?_⟩
  · have := hmB.standardBorel
    have hm' : Measurable (B.domRestrict g) :=
      (continuousOn_iff_continuous_domRestrict.mp hX).measurable.comp
        ((hc.comp measurable_subtype_coe).subtype_mk (h := fun z : B => hmap z.property))
    exact hm'.measurableEmbedding fun u v huv => Subtype.ext (hbc.injective
      (hi (hmap u.property) (hmap v.property) huv))
  · exact Set.Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact ⟨c z,hmap hz,rfl⟩)
      (by
        rintro _ ⟨q,hq,rfl⟩
        refine ⟨b q,?_,show X (c (b q)) = X q from congrArg X (hcb q)⟩
        rw [hB,mem_preimage,hcb q]
        exact hq)

end RemovableSingularityLean.IntrinsicFlux
