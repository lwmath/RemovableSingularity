/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPair
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLogNormal
import RemovableSingularityLean.IntrinsicFlux.FluxStarBounds
import RemovableSingularityLean.IntrinsicFlux.FluxTurnYoung
import Mathlib.Tactic.Positivity

/-!
# Endpoint cost at a good start

§5. Use the actual endpoint in the covector.
The same small Young parameter multiplies the squared defect
and the squared logarithmic derivative.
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

variable {K Y : Set E3} {H δ c₁ b₁ u : ℝ} {D₁ : E3 → ℝ≥0∞} {B : Set ℝ} {ψ : E3 → ℝ}

theorem flux_endpoint_norm {F : ℝ → E3 → E3 → Prop} {s f : E3 → ℝ}
    {x : E3} {β : E3 × E3 → Cov} {m : ℝ} (hs : 0 < s x)
    (hb : ‖β (x,ν x)‖ ≤ m) (hx : (2*π*s x,x) ∈ fluxShiftDomain F) :
    let y := fluxShiftPoint F (2*π*s x,x)
    E |fluxTurnEndpoint F ν β s f x| ≤ E (f x^2 / (s x * (2*π*s x)) * (m*‖ν y-ν x‖)) := by
  intro y
  unfold fluxTurnEndpoint
  dsimp only
  rw [indicator_of_mem hx,abs_mul,abs_of_nonneg (by positivity : 0 ≤ f x^2 / (s x * (2*π*s x)))]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((β (x,ν x)).le_of_opNorm_le hb (ν y-ν x)) (by positivity))

theorem flux_good_endpoint (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {F : ℝ → E3 → E3 → Prop}
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c₁)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb₁ : b₁ ∈ Ioc (0:ℝ) (1/8))
    (hbδ : 3*b₁ ≤ δ) (hbc : 3*b₁ ≤ c₁) (hu : u ∈ Ioc (0:ℝ) (1/4)) (hsmall : 24*δ ≤ u)
    (hψ : FluxSheetHeight S Y ν (fluxRadius S P d k) F b₁ ψ)
    {β : E3 × E3 → Cov} {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η)
    (hβ : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ m)
    (f : E3 → ℝ) {x : E3} (hx : x ∈ Y) :
    let s := fluxRadius S P d k
    let y := fluxShiftPoint F (2*π*s x,x)
    let w := fun p => ψ p • ν p
    let Z := gapLogGradient (fluxTurnDomain S Y s b₁) w
    let M := fluxCurvatureStar S s u
    E |fluxTurnEndpoint F ν β s f x| ≤
      E η * ((E |f x| * D₁ x / E (s x))^2 + (E |f x| * E ‖Z x‖)^2) +
      E ((24*m)^2 / (4*η)) * ((E |f x|)^2 * ((E ‖w x‖ / (E (s x))^2)^2 + (E (M y))^2)) := by
  intro s y w Z M
  obtain ⟨hx',hy,_,hr,hxy,hD,_⟩ := hY.1 x hx
  have hx₀ := flux_turn_ball_half hsel hK hx' hx'.1 ((intrinsicEDist_self hx'.1).trans_lt
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hr)))
  have hb : ‖β (x,ν x)‖ ≤ m := hβ _ ⟨hx₀.2,by
    rw [mem_sphere,dist_zero_right]; exact ((hν x hx₀).2.self_of_nhdsWithin hx'.1).1⟩
  refine (flux_endpoint_norm (f := f) hr hb (show (2*π*s x,x) ∈ fluxShiftDomain F
    from ⟨y,hxy⟩)).trans ?_
  have hn := flux_turn_log_normal hs hsel hK hν hY hδ hb₁ hbδ hbc hu hsmall hψ hx
  have h := flux_good_young (a := f x) hm hη hr hn (norm_nonneg _)
    (flux_star_bounds hs hsel hu hy).1 ENNReal.toReal_nonneg (norm_nonneg _)
  rwa [ENNReal.ofReal_toReal (hD.trans ENNReal.ofReal_lt_top).ne] at h

end RemovableSingularityLean.IntrinsicFlux
