/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSheetNormals
import RemovableSingularityLean.IntrinsicFlux.FluxNormalImplicit
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith

/-!
# Local regularity of the glued height

§5. Solve the local implicit equation at a chosen
intersection. The new points remain in the intrinsic uniqueness
ball, hence the local solution agrees with the global height on
a surface neighborhood.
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
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞}
    {δ c b : ℝ}

theorem flux_sheet_local (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) {f : E3 → ℝ} (hf : FluxSheetHeight S Y ν (fluxRadius S P d k) F b f)
    {p : E3} (hp : p ∈ fluxTurnDomain S Y (fluxRadius S P d k) b) :
    ∃ g : E3 → ℝ, ContDiffAt ℝ 1 g p ∧ g =ᶠ[𝓝[S] p] f ∧
      ∀ᶠ z in 𝓝[S] p, z + g z • ν z ∈ S := by
  obtain ⟨hp,x,hx,hd⟩ := hp
  let r := fluxRadius S P d k x
  let y := fluxShiftPoint F (2*π*r,x)
  let q := p + f p • ν p
  obtain ⟨hp',hq,_,_,_,hn,_⟩ := flux_sheet_normals hs hsel hK hν hY hδ hb hsmall hf hx hp hd
  obtain ⟨g,hg,hgp,hgS⟩ := flux_normal_implicit hs hp hq.1 rfl (hν p hp') (hν q hq)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hn).ne'
  let X := fun z => z + g z • ν z
  have ht : Tendsto X (𝓝[S] p) (𝓝[S] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hgS⟩
    have hX : ContinuousWithinAt X S p := continuousWithinAt_id.add
      (hg.continuousAt.continuousWithinAt.smul (hν p hp').1)
    have he : X p = q := by simp only [X,q,hgp]
    exact he ▸ hX.tendsto
  have hh (z) (hz : z ∈ S) (hdz : D S x z < E (b*r)) : FluxLands S ν y z r (f z) := by
    obtain ⟨h₁,h₂,_⟩ := hf z hz x hx hdz
    exact flux_turn_lands hY hδ hb hsmall hc hx hx hdz hdz (f z) h₁ h₂
  have hv := (mass_distance_continuous hs y q hq.1).tendsto.comp ht
  have hb' : ∀ᶠ z in 𝓝[S] p, D S y (X z) < E ((1/512*r)/4) :=
    hv.eventually (gt_mem_nhds (hh p hp hd).2)
  refine ⟨g,hg,?_,hgS⟩
  filter_upwards [self_mem_nhdsWithin,hgS,hb',
    (mass_distance_continuous hs x p hp).eventually (gt_mem_nhds hd)] with z hz hS h₁ h₂
  exact (flux_turn_hit hs hsel hK hν hY hδ hb hsmall hx hz h₂).2 _ _ ⟨hS,h₁⟩ (hh z hz h₂)

end RemovableSingularityLean.IntrinsicFlux
