/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSheetLocal
import RemovableSingularityLean.IntrinsicFlux.FluxSheetScale
import RemovableSingularityLean.IntrinsicFlux.FluxSignedHeightGradient
import RemovableSingularityLean.IntrinsicFlux.FluxAbsoluteHeight
import RemovableSingularityLean.IntrinsicFlux.FluxSheetZero
import Mathlib.Tactic.Linarith

/-!
# Uniform height and derivative bounds on the normal graph

§5. Use the implicit lift at the point of evaluation
to differentiate the signed height. The absolute height has the
same gradient norm even on components where the sheets agree.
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

theorem flux_sheet_estimate (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) {f : E3 → ℝ} (hf : FluxSheetHeight S Y ν (fluxRadius S P d k) F b f)
    {p : E3} (hp : p ∈ fluxTurnDomain S Y (fluxRadius S P d k) b) :
    let w := fun z => f z • ν z
    let h := fun z => ‖w z‖
    ContDiffWithinAt ℝ 1 w S p ∧ ContDiffWithinAt ℝ 1 h S p ∧
      0 < fluxRadius S P d k p ∧
      h p / fluxRadius S P d k p + ‖gapBaseGradient S h p‖ ≤ 626*δ ∧
      h p * (1+gapBaseCurvature S p) + ‖gapBaseGradient S h p‖ ≤ 842*δ := by
  intro w h
  obtain ⟨g,hg,he,hgraph⟩ := flux_sheet_local hs hsel hK hν hY hδ hb hsmall hc hf hp
  have hz := flux_sheet_zero hs hsel hK hν hY hδ hb hsmall hc hf hp
  obtain ⟨hp,x,hx,hd⟩ := hp
  obtain ⟨hp',hq,hnp,_,hdiff,hn,ht,_⟩ :=
    flux_sheet_normals hs hsel hK hν hY hδ hb hsmall hf hx hp hd
  obtain ⟨hpos,h₁,h₂,h₃⟩ := flux_sheet_scale hsel hY hδ hb hsmall hx hp hd ht
  have hgrad := flux_signed_height_gradient (f := g) (ν := ν) hs hp hq.1
    (by rw [he.self_of_nhdsWithin hp]) (hν p hp') (hν _ hq) hn hg hgraph
  rw [he.self_of_nhdsWithin hp] at hgrad
  obtain ⟨hw,hh,he'⟩ := flux_absolute_height hs hp (hν p hp') hg he hz
  have heq : h p = |f p| := by simp [h,w,norm_smul,hnp]
  refine ⟨hw,hh,hpos,?_⟩
  rw [heq, show ‖gapBaseGradient S h p‖ = _ from he']
  constructor <;> linarith

end RemovableSingularityLean.IntrinsicFlux
