/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitJump
import RemovableSingularityLean.IntrinsicFlux.FluxHitJoint
import RemovableSingularityLean.IntrinsicFlux.FluxHitLift

/-!
# Total jump along a turn as a measurable surface function

§5. Count matches with their full walk lists,
including repeated circuits. Lift this cost to the disjoint open
arc images before inserting the test function.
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

theorem flux_hit_surface {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let J := fluxHitJump A T ε b c L g
    ∃ W : E3 → ℝ≥0∞, Measurable W ∧
      ∀ i r x, x ∈ Ioo 0 (L i r) → W (g i (r,x)) =
        fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (J r) i x := by
  intro J
  let Z := fluxContributing S P V d k
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  let w := fun i (z : Q) =>
    fluxShiftCost (fun j => L j z.1) (FluxArcNext L g z.1) (2*π*z.1) (J z.1) i z.2
  have hw (i) : Measurable (w i) :=
    flux_hit_joint (L := L) (R := FluxArcNext L g) (w := J)
      (fun j => ((ha.2 j.1).1 j.2).2.2.1)
      (flux_arc_matching hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha).1
      (flux_hit_jump_measurable hs hproper ho hd hk hsel ha) i
  exact flux_hit_lift hsel ha hw

end RemovableSingularityLean.IntrinsicFlux
