/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutEnergy
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnGap
import RemovableSingularityLean.IntrinsicFlux.FluxGapRestrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic energy on the selected starts

§5. Choose the stationary return graph before
testing with the distance cutoff. Charge its derivative to the
discarded exterior weight and the original core energy.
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


theorem flux_turn_log {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ δ₀ C : ℝ, δ₀ ∈ Ioc (0:ℝ) (1/1000000) ∧ 0 < C ∧
    ∀ (G : E3 × E3 → ℝ) (W : Set E3),
      IsOpen W →
      (∀ y z : E3, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ W, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ W, ∀ n : E3, ‖n‖ = 1 →
        (l ≤ G (y, n) ∧ G (y, n) ≤ l⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => G (u, v)) y n l⁻¹ ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ {S V K P Y Ω : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
      {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞} {δ c b : ℝ},
      stationary (fun y v => G (y,v)) S Ω →
      (∀ p ∈ S ∩ closedBall (0:E3) (1/2), Ω ∈ 𝓝 p ∧ ball p (2*ρ) ⊆ W) →
      embedded_surface S → FluxTurnSelection S V K H d k P A T →
      K ⊆ ball (0 : E3) (1/4) →
      (∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      let s := fluxRadius S P d k
      let U := fluxTurnDomain S Y s b
      FluxTurnEnds S V Y ν s F D₁ δ c → δ ∈ Ioc (0:ℝ) δ₀ →
      b ∈ Ioc (0:ℝ) (1/8) → 3*b ≤ δ → 3*b ≤ c →
      MeasurableSet Y →
      ∃ ψ : E3 → ℝ, FluxSheetHeight S Y ν s F b ψ ∧
        let w := fun z => ψ z • ν z
        ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) → 0 < d →
        ∀ {L : ℝ≥0∞}, (∫⁻ x in Yᶜ, E (f x ^ 2 / s x ^ 2)
          ∂(surfaceMeasure E3).restrict (fluxOmega S P d k)) ≤ L →
        let W₀ := ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3
        (∫⁻ x in Y, (E |f x| * E ‖gapLogGradient U w x‖)^2 ∂surfaceMeasure E3) ≤
          E C * (2*W₀ + E (2 * (80/b)^2) * (L + E (2 * (40/(k*d))^2) * W₀)) := by
  obtain ⟨δ₀,C,hδ₀,hC,hgap⟩ := flux_turn_gap hρ hl hl'
  refine ⟨δ₀,C,hδ₀,hC,?_⟩
  intro G W ho hhom hreg hell S V K P Y Ω H d k A T ν F D₁ δ c b hstat hm hs hsel hK hν
    s U hY hδ hb hsmall hc hmeas
  obtain ⟨ψ,hψ,hg⟩ := hgap G W ho hhom hreg hell hstat hm hs hsel hK hν hY hδ hb hsmall hc
  refine ⟨ψ,hψ,?_⟩
  intro w f hlip hf hd L hbad W₀
  have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
  have hcopy := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hcopy
  obtain ⟨_,_,hl',hcomp,_,_,hsub,_⟩ := htest hlip hb'
  have hy : Y ⊆ S ∩ V := fun x hx => (hY.1 x hx).1
  obtain ⟨hφ,hφc,he,hcost⟩ := flux_cut_energy hs hsel hy hb hcomp hsub hl' hmeas hbad
  obtain ⟨hiR,hiZ,h⟩ := hg _ hφ hφc
  refine (flux_gap_restrict (flux_turn_domain_mem hY hb.1) he ?_ hC.le hiR hiZ h).trans
    (mul_le_mul_right hcost _)
  intro p _
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))

end RemovableSingularityLean.IntrinsicFlux
