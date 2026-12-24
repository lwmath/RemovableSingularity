/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallNext
public import RemovableSingularityLean.OneSidedCurvature.TubeWallIter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for the finite collection of restrictions

§4. A single clearance holds at every step.
Choose the cost and threshold before choosing the windows or
the number of steps.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "B" => ball (0 : E3) 1

theorem tube_wall_steps (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {p : ℝ} (hp : 0 < p) :
    ∃ γ M : ℝ, 0 < γ ∧ 1 ≤ M ∧ ∀ {d : ℝ},
      0 < d → ∀ β N : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ ε ∈ Ioc (0 : ℝ) 1,
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
      tubeChordBounds F J₀ →
    ∀ {K V : ℕ → Set E3} {k : ℕ},
      (∀ j ≤ k, IsOpen (V j) ∧ V j ⊆ closedBall 0 (1 / 2) ∧
        IsCompact (K j) ∧ cthickening d (K j) ⊆ V j ∩ ball 0 (1 / 4)) → ∀ j ≤ k,
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {ρ τ A Z : ℝ} {S : Set E3} {e : E3} {w : E3 → ℝ}
      {D D₀ : Set Plane},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      let T := tubeWallRemainder S P h D₀ Z
      let f := fun x => E ((h x + τ) ^ (-p))
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      ‖e‖ = 1 →
      (∀ z ∈ V j, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ V j, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ V j, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      tubeWallStage F S (V j) e h →
      ρ ∈ Ioc (0 : ℝ) ε → 0 < τ → (∀ x ∈ S, h x + τ ≤ 1) → ρ ^ 2 ≤ Z →
      (∀ y ∈ S, P y ∈ cthickening ρ D → h y ≤ M * ρ ^ 2 → y ∈ K j) →
      μ S ≤ E A → A ≤ ρ ^ (-β) → IsOpen D → IsOpen D₀ → Convex ℝ D₀ →
      (∀ p ∈ D₀, closedBall p (5 * d) ⊆ D) → (∀ p ∈ D₀, ∀ q ∈ D₀, dist p q ≤ N) →
      (∫⁻ x in T, f x ∂μ) ≤ E (C * (ρ ^ 4) ^ γ) * (∫⁻ x in S, f x ∂μ) +
        E ((ρ ^ 4) ^ (-p)) * E A := by
  obtain ⟨γ,M,hγ,hM,hiter⟩ := tube_wall_iter hN hW hΛ hl hL hJ₀ hp
  refine ⟨γ,M,hγ,hM,?_⟩
  intro d hd β N
  obtain ⟨C,hC,ε,hε,hcost⟩ := hiter hd hd hd β N
  refine ⟨C,hC,ε,hε,?_⟩
  intro F hb hh hf hell hu₃ hjoint
    K V k hv j hj i ρ τ A Z S e w D D₀ h P T f hi he hw hd' hm hstage hρ hτ hH hZ hcover
    hμ hA ho ho' hc hball hdiam
  obtain ⟨href,hs,hp₀,hmiss,hstat,hstable,hor,hfoot⟩ := hstage
  obtain ⟨hoV,hu,hk,hku⟩ := hv j hj
  exact hcost hb hh hf hell hu₃ hjoint hk hoV hku hu hi he hw hd' hm href hs hp₀ hmiss hstat hstable hor hfoot hρ hτ hH hZ
    hcover hμ hA ho ho' hc hball hdiam

end RemovableSingularityLean.OneSidedCurvature
