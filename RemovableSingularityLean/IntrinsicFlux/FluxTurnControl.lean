/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEndpointIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnEndpoints
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLog
import RemovableSingularityLean.IntrinsicFlux.FluxTurnAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angular integral with all interface costs displayed

§5. Use one jump weight and the same
levels for the signed average, selection, return graph and shift
integrals. The threshold is chosen before the surface and test.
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

theorem flux_turn_control {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ δ₀ C : ℝ, δ₀ ∈ Ioc (0:ℝ) (1/1000000) ∧ 0 < C ∧
    ∀ {u δ η : ℝ}, u ∈ Ioc (0:ℝ) (1/4) → δ ∈ Ioc (0:ℝ) δ₀ → 24*δ ≤ u → 0 < η →
    ∀ H d k m L₀' : ℝ,
    ∀ (G : E3 × E3 → ℝ) (W' : Set E3),
      IsOpen W' →
      (∀ y z : E3, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ W', ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ W', ∀ n : E3, ‖n‖ = 1 →
        (l ≤ G (y, n) ∧ G (y, n) ≤ l⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => G (u, v)) y n l⁻¹ ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ {S U V K P Ω : Set E3} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      stationary (fun y v => G (y,v)) S Ω →
      (∀ p ∈ S ∩ closedBall (0:E3) (1/2), Ω ∈ 𝓝 p ∧ ball p (2*ρ) ⊆ W') →
      embedded_surface S → proper_in S U → IsOpen U →
      0 < d → d ≤ 1/8 → 0 < k → K ⊆ ball (0 : E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {G₀ : ℝ}, 0 ≤ G₀ → G₀ * (2*d)^2 ≤ 1/8 →
      (∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G₀) →
      ∀ {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
        {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
        {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3},
      FluxLevelArcs S V P d k ν A T ε a b c L g →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
      (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ {β : E3 × E3 → Cov}, 0 ≤ L₀' → ContDiff ℝ ∞ β →
      (∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀') →
      0 ≤ m → (∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ m) →
      let s := fluxRadius S P d k
      let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
      let J₀ := fluxTraceSum (fluxContributing S P V d k) A T (fun x => f x ^ 2 / s x)
      let W := ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3
      let W₁ := ∫⁻ x in S, fluxStarEnergy S s f u x ∂surfaceMeasure E3
      let c₁ := (min (min (1/32) (1/32)) (δ^2/185))^2
      let b₁ := min c₁ δ / 3
      let c₀ := E (2*π)
      let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
      let C₀ := 2 * (c₀^2 + 1) * (2 * (D₀ + 1) + (E 14)^2 * c₀^2)
      let R := (2*C₀ + 4*c₀^2)*W + (4*E svAreaFactor*c₀)*J₀
      let L₀ := E 16 * (E svAreaFactor * J₀ + W) + E (2 * (40/(k*d))^2) * W + (E δ)⁻¹^2 * R
      let R₁ := E C * (2*W + E (2 * (80/b₁)^2) * (L₀ + E (2 * (40/(k*d))^2) * W))
      let C₁ := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
      let C₂ := 2 * (c₀^2 + 1) * (1 + (E 8)^2 * c₀^2)
      let H₀ := (2*(E 32)^2)*(C₁ * W) + (2*(E 576)^2+1)*(C₂ * W₁)
      let C₃ := E m + E L₀' + 9 * E m * c₀^2 + E L₀' * C₁
      Integrable (fluxSurfaceTurn S ν β s f) μ ∧
        E |∫ x, fluxSurfaceTurn S ν β s f x ∂μ| ≤
          C₃ * W + (E η * (R + R₁ + L₀) + E ((24*m)^2 / (4*η)) * (H₀ + C₁ * W)) := by
  obtain ⟨δ₀,C,hδ₀,hC,hlog⟩ := flux_turn_log hρ hl hl'
  refine ⟨δ₀,C,hδ₀,hC,?_⟩
  intro u δ η hu hδ hδu hη H d k m L₀'
    G W' hv hhom hreg hell S U V K P Ω A T hstat hmarg hs hproper ho hd hd' hk hK hsel
    ν hν G₀ hG hsmall hGauss ε a b c L g ha f hlip hf β hL hβ hD hm hval s μ J₀ W W₁
    c₁ b₁ c₀ D₀ C₀ R L₀ R₁ C₁ C₂ H₀ C₃
  have hd₁ : δ ≤ 1/1000000 := hδ.2.trans hδ₀.2
  obtain ⟨B,hb,hbound,havg⟩ := flux_turn_average hs hproper ho hd hd' hk hK hsel hν
    hG hsmall hGauss ha hlip hf
  obtain ⟨J,_,_,hend⟩ := flux_turn_endpoints hs hproper ho hd hd' hk hK hsel hν
    hG hsmall hGauss ha
  obtain ⟨hDm,hDr,hc₁,Y,hmeas,hbad,_,hy,hY⟩ :=
    hend hlip hf hb hbound δ ⟨hδ.1,by linarith only [hd₁]⟩ (1/32) (by norm_num)
  have hb₁ : 0 < b₁ := div_pos (lt_min hc₁.1 hδ.1) (by norm_num)
  have hbδ : 3*b₁ ≤ δ := by unfold b₁; linarith only [min_le_right c₁ δ]
  have hbc : 3*b₁ ≤ c₁ := by unfold b₁; linarith only [min_le_left c₁ δ]
  have hbmax : b₁ ≤ 1/8 := by linarith only [hbδ,hd₁]
  obtain ⟨ψ,hψ,hZ⟩ := hlog G W' hv hhom hreg hell hstat hmarg hs hsel hK hν hY hδ
    ⟨hb₁,hbmax⟩ hbδ hbc hmeas
  have hsub : Y ⊆ fluxOmega S P d k := fun x hx => (hy x hx).1
  have htest := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest'⟩ := htest
  obtain ⟨_,_,hl₁,hcomp,_⟩ := htest' hlip (fun x hx hn =>
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hn))
  have hret := flux_endpoint_integral hs hsel hK hν hd' ha hb hY ⟨hδ.1,hd₁⟩ hb₁ hu hδu hψ
    hmeas hsub hproper ho hd hl₁ hcomp hf hbound hbδ hbc hbmax hm hη hval hDm hDr
    (hZ hlip hf hd hbad) hbad
  obtain ⟨hi,_,havg',_⟩ := havg hL hβ hD hm hval
  refine ⟨hi,?_⟩
  let z := ∫ x, fluxSurfaceTurn S ν β s f x ∂μ
  let t := ∫ x, fluxTurnEndpoint (FluxShiftRel L g B) ν β s f x ∂μ
  have he : |z| ≤ |z-t| + |t| := by simpa only [sub_add_cancel] using abs_add_le (z-t) t
  refine (ENNReal.ofReal_le_ofReal he).trans (ENNReal.ofReal_add_le.trans
    (add_le_add havg' ?_))
  change E ‖∫ x, fluxTurnEndpoint (FluxShiftRel L g B) ν β s f x ∂μ‖ ≤ _
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
    (ENNReal.ofReal_toReal_le.trans ?_)
  simp only [Real.norm_eq_abs]
  exact hret

end RemovableSingularityLean.IntrinsicFlux
