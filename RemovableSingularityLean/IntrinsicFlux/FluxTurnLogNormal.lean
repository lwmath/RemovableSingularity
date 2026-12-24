/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHeightCenter
import RemovableSingularityLean.IntrinsicFlux.FluxLogHeight
import RemovableSingularityLean.IntrinsicFlux.FluxSignedHeightReverse
import RemovableSingularityLean.IntrinsicFlux.FluxSheetLocal
import RemovableSingularityLean.IntrinsicFlux.FluxSheetScale
import Mathlib.Tactic.Linarith

/-!
# Comparing the terminal normal with the initial normal

§5. On coincident components the second comparison
costs nothing. Else the signed derivative is the height times the
logarithmic derivative on the actual graph domain.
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

theorem flux_turn_log_normal (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/4)) (hd : 24*δ ≤ u)
    {f : E3 → ℝ} (hf : FluxSheetHeight S Y ν (fluxRadius S P d k) F b f)
    {x : E3} (hx : x ∈ Y) :
    let s := fluxRadius S P d k
    let y := fluxShiftPoint F (2*π*s x,x)
    let w := fun z => f z • ν z
    let U := fluxTurnDomain S Y s b
    ‖ν y - ν x‖ ≤ 24*s x*(D₁ x).toReal*fluxCurvatureStar S s u y +
      4*(‖w x‖ * ‖gapLogGradient U w x‖) := by
  intro s y w U
  have hconn := (flux_height_center hs hsel hK hν hY hδ hb.1 hu hd hf hx).1
  refine (norm_sub_le_norm_sub_add_norm_sub (ν y) (ν (x+w x)) (ν x)).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hconn) ?_)
  rw [norm_sub_rev]
  by_cases hz : f x = 0
  · simp [w,hz]
  have hU : x ∈ U := flux_turn_domain_mem hY hb.1 hx
  obtain ⟨g,hg,he,hgraph⟩ := flux_sheet_local hs hsel hK hν hY hδ hb hsmall hc hf hU
  have h₀ := (hY.1 x hx).1.1
  have hdist : D S x x < E (b*s x) := (intrinsicEDist_self h₀).trans_lt
    (ENNReal.ofReal_pos.mpr (mul_pos hb.1 (hY.1 x hx).2.2.2.1))
  obtain ⟨hp,hq,_,_,_,hn,ht,_⟩ :=
    flux_sheet_normals hs hsel hK hν hY hδ hb hsmall hf hx h₀ hdist
  have hcurv := (flux_sheet_scale hsel hY hδ hb hsmall hx h₀ hdist ht).2.2.2
  have hlog := flux_log_height hs hU (fun _ h => h.1)
    (fun _ h => flux_turn_domain_open hs h) (hν x hp).2 hg he hz
  rw [← hlog]
  refine flux_signed_height_reverse (f := g) hs h₀ hq.1
    (by rw [he.self_of_nhdsWithin h₀]) (hν x hp) (hν _ hq) hn hg hgraph ?_
  rw [he.self_of_nhdsWithin h₀]
  linarith only [hδ.2,hcurv]

end RemovableSingularityLean.IntrinsicFlux
