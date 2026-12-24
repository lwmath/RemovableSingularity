/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCirclePath
import RemovableSingularityLean.IntrinsicFlux.FluxCircleRegular

/-!
# Circle comparison at all arclength positions

§5. Work off a single null set of starting points,
independent of time. The final parameter may equal the length of
the last interval, so this includes the actual corner positions.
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

/-- Arclength travel with a possible terminal hit at the end of the last interval. -/
@[expose] def FluxCircleReach {ι : Type} (L : ι → ℝ → ℝ) (g : ι → Q → E3)
    (B : Set ℝ) (t : ℝ) (x y : E3) : Prop :=
  0 ≤ t ∧ ∃ r ∈ B, ∃ (p : List ι), ∃ i j u v,
    p.head? = some i ∧ p.getLast? = some j ∧ p.IsChain (FluxArcNext L g r) ∧
    (∀ m ∈ p, 0 < L m r) ∧ u ∈ Ioo 0 (L i r) ∧ v ∈ Ioc 0 (L j r) ∧
    u + t = ((p.map fun m => L m r).sum - L j r) + v ∧
    g i (r,u) = x ∧ g j (r,v) = y

theorem flux_circle_reach {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {J : E3 → ℝ≥0∞}
    (hJ : ∀ i r x, x ∈ Ioo 0 (L i r) → J (g i (r,x)) =
      fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (fluxHitJump A T ε b c L g r) i x)
    {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let e := fluxDirection S s
    let D₀ := fluxTurnDefect S s F J
    ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k),
      x ∈ closure {y ∈ S | f y ≠ 0} → D₀ x < 1 → ∀ t, t ≤ 2*π*s x → ∀ y,
      FluxCircleReach L g B t x y →
        E ‖y - fluxCircle (s x) t x (e x) (tubeCross (ν x) (e x))‖ ≤ E (3*s x) * D₀ x := by
  intro s F e D₀
  have hp := flux_circle_path hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hb hJ
  filter_upwards [flux_circle_regular hs hsel ha hd hf hp] with x hx hK' hD t ht y hy
  obtain ⟨ht',r,hr,p,i,j,u,v,hi,hj,hc,hl,hu,hv,he,hx',hy'⟩ := hy
  have hrad : s x = r := by
    rw [← hx']
    exact ((((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hu).2.2.2.1
  subst r
  have h := hx hK' hr i j u v t p hi hj hc hl hu hv he ⟨ht',ht⟩
  rw [hx',hy'] at h
  exact h hD

end RemovableSingularityLean.IntrinsicFlux
