/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcContinue
public import RemovableSingularityLean.IntrinsicFlux.FluxCrossingBound
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftHitSum

/-!
# Counting jumps from starting points of oriented walks

§5. A buffered corner is the terminal position of
exactly one arc. Reflection of starting coordinates gives the
length bound even for repeated turns on a short component.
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

/-- The terminal jump assigned to each positive arc. Seams have zero weight. -/
@[expose] noncomputable def fluxHitWeight {ι : Type} (S V : Set E3) (s f : E3 → ℝ)
    (d : ℝ) (L : ι → ℝ → ℝ) (g : ι → Q → E3) (r : ℝ) : ι → ℝ≥0∞ :=
  let X := fun i => g i (r,L i r)
  {i | 0 < L i r ∧ X i ∈ fluxLevelCorners S V s d r}.indicator
    (fun i => E (f (X i) ^ 2 / s (X i) * Metric.diam (fluxIncoming S s (X i))))

theorem flux_hit_level {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (f : E3 → ℝ) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let R := FluxArcNext L g
    let w := fluxHitWeight S V s f d L g
    ∀ᵐ r : ℝ, ∀ t : ℝ,
      (∑' i : ↥Z × ℕ, ∫⁻ x in Ioo 0 (L i r),
        fluxShiftCost (fun j => L j r) (R r) t (w r) i x) ≤
          E t * fluxCrossingMass S V s f d r := by
  intro Z s R w
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  have hc := flux_arc_corner hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  have hm := (flux_arc_matching hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha).2
  filter_upwards [hc,hm] with r hr hmatch
  intro t
  let X := fun i => g i (r,L i r)
  let C := fluxLevelCorners S V s d r
  let I := {i | 0 < L i r ∧ X i ∈ C}
  let W := fun x => E (f x ^ 2 / s x * Metric.diam (fluxIncoming S s x))
  have hi : BijOn X I C := by
    refine ⟨fun _ h => h.2,hmatch.2.1.mono fun _ h => h.1,?_⟩
    intro x hx
    obtain ⟨i,hL,he⟩ := (hr x hx).2
    exact ⟨i,⟨hL,show X i ∈ C from by unfold X; rw [he]; exact hx⟩,he⟩
  have he : (∑' j, w r j) = fluxCrossingMass S V s f d r := by
    change (∑' j, I.indicator (W ∘ X) j) = ∑' x : C, W x
    rw [← tsum_subtype]
    exact tsum_comp_eq_tsum_of_bijective hi.bijective (fun x => W x)
  rw [← he]
  exact flux_shift_hit_sum hmatch.2.2.2 t (w r)

end RemovableSingularityLean.IntrinsicFlux
