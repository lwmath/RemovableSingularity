/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcDistance
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftBackward
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftDistance
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftMap

/-!
# Reachability in the buffered region

§5. The ambient distance to a matching point is at most
the distance traveled. Thus a single ball at the initial position
supplies the needed margin at every intervening end. Both orientations
use the same set of regular levels.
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

theorem flux_shift_dist (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} {t : ℝ} {x y : E3} (h : FluxShiftRel L g B t x y) :
    dist x y ≤ t := by
  obtain ⟨ht,r,_,p,i,j,u,v,hp,rfl,rfl⟩ := h
  exact flux_shift_distance (γ := fun i x => g i (r,x))
    (flux_arc_distance ha r) (fun _ _ h => h.2.2) ht hp

/-- All displacements with room for the interface buffer are available
unless the terminal position is among the possible ends. -/
@[expose] def FluxShiftAvailable {ι : Type} (V : Set E3) (d : ℝ)
    (L : ι → ℝ → ℝ) (g : ι → Q → E3) (B : Set ℝ) : Prop :=
  FluxShiftLevels L g B ∧ ∀ r ∈ B, ∀ i, ∀ x ∈ Ioo 0 (L i r), ∀ t : ℝ, 0 ≤ t →
    closedBall (g i (r,x)) (t + 13/4*d) ⊆ V →
    FluxShiftOffEnds (fun k => L k r) i x t →
    (∃ y, FluxShiftRel L g B t (g i (r,x)) y) ∧
    (∃ y, FluxShiftRel L g B t y (g i (r,x)))

theorem flux_shift_available {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    ∃ B, FluxShiftAvailable V d L g B := by
  obtain ⟨B,hB,hstep⟩ := flux_shift_levels hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  refine ⟨B,hB,?_⟩
  intro r hr i x hx t ht hb hreg
  let γ := fun j u => g j (r,u)
  let R := FluxArcNext L g r
  have hdγ := flux_arc_distance ha r
  have hfin := (hB.2.2 r hr).1
  have hball (y : E3) (hy : dist (γ i x) y ≤ t) : closedBall y (13/4*d) ⊆ V := by
    intro z hz
    refine hb (mem_closedBall.mpr ?_)
    rw [dist_comm]
    exact (dist_triangle _ y _).trans (add_le_add hy (dist_comm y z ▸ mem_closedBall.mp hz))
  constructor
  · have hn (j) (hj : 0 < L j r) (hy : dist (γ i x) (γ j (L j r)) ≤ t) :
        ∃ m, R j m ∧ 0 < L m r ∧ γ j (L j r) = γ m 0 := by
      obtain ⟨m,hm,_⟩ := (hstep r hr j hj).1 (fun _ => hball _ hy)
      exact ⟨m,hm,hm.2⟩
    obtain ⟨p,j,y,hp⟩ := flux_shift_interior (γ := γ) (R := R)
      hfin hdγ ht hx (fun p => (hreg p).1) hn
    exact ⟨γ j y,ht,r,hr,p,i,j,x,y,hp,rfl,rfl⟩
  have hn (j) (hj : 0 < L j r) (hy : dist (γ i x) (γ j 0) ≤ t) :
      ∃ m, R m j ∧ 0 < L m r ∧ γ m (L m r) = γ j 0 := by
    obtain ⟨m,hm,_⟩ := (hstep r hr j hj).2 (fun _ => hball _ hy)
    exact ⟨m,hm,hm.1,hm.2.2⟩
  obtain ⟨p,j,y,hp⟩ := flux_shift_interior_backward (γ := γ) (R := R)
    hfin hdγ ht hx (fun p => (hreg p).2) hn
  exact ⟨γ j y,ht,r,hr,p,j,i,y,x,hp,rfl,rfl⟩

end RemovableSingularityLean.IntrinsicFlux
