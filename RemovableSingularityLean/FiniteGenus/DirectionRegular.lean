/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionUniform
public import RemovableSingularityLean.FiniteGenus.DirectionInterior
import RemovableSingularityLean.FiniteGenus.DirectionRepresentative
import RemovableSingularityLean.FiniteGenus.DirectionLift
import RemovableSingularityLean.FiniteGenus.DirectionSmall
import Mathlib.Tactic.Linarith

/-!
# Joint estimates on the actual stationary family

§3. Compactness gives a single positive scale
threshold for all directions, all labels needed in centering and the
whole quarter-ball. The estimates hold for the same family that
satisfies the stationary graph equation.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set RemovalCriteria
open scoped RealInnerProductSpace

local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)
local notation "P" => (E3 × E3) × ℝ

theorem direction_regular (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    {F : E3 → E3 → ℝ} {l C ε : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w)
    (hC : 0 ≤ C) (hm : directionModulus F C) (he : 0 < ε) :
    ∃ ρ > 0, ∀ h : ℝ, 0 < h → h ≤ ρ →
      ∃ (V : P → ℝ) (δ : ℝ), directionFamily (fun x => F (h • x)) δ V ∧
        ∀ p : E3 × E3, p.1 ∈ O → 1 / 2 < ‖p.2‖ → ∀ t ∈ Icc (-3 / 4 : ℝ) (3 / 4),
          directionEstimates V ε (p,t) := by
  obtain ⟨δ,hδ,ρ,hρ,hfam⟩ := direction_family hdir hext hsch hl hh hF hell
  suffices hs : ∃ r > 0, ∀ h : ℝ, 0 < h → h ≤ r → ∀ V,
      directionFamily (fun x => F (h • x)) δ V →
      ∀ p : E3 × E3, p.1 ∈ O → 1 / 2 < ‖p.2‖ → ∀ t ∈ Icc (-3 / 4 : ℝ) (3 / 4),
        directionEstimates V ε (p,t) by
    obtain ⟨r,hr,hget⟩ := hs
    refine ⟨min (ρ / 2) r,lt_min (half_pos hρ) hr,?_⟩
    intro h h₀ h₁
    obtain ⟨V,hV⟩ := hfam h (by
      rw [abs_of_pos h₀]
      exact (h₁.trans (min_le_left _ _)).trans_lt (half_lt_self hρ))
    exact ⟨V,δ,hV,hget _ h₀ (h₁.trans (min_le_right _ _)) V hV⟩
  apply direction_uniform
  intro x hx n hn t ht
  have hx' : ‖x‖ ≤ 1 / 4 :=
    mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx)
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  obtain ⟨i,u,g,hi,hc,hz,hs⟩ := direction_classical hdir hsch hl hh hF hell (lt_min hδ one_pos) hn
  obtain ⟨_,_,j,hij,_,_⟩ := hs.self_of_nhds
  have hj := direction_interior hC hm ht' (hc t).1 (hc t).2 hz hs
  obtain ⟨hf,hg,hz'⟩ := direction_lift (t := t) hi hij hx' hz hj
  filter_upwards [direction_small hf hg hz' he, direction_representative (x := x) hs ht']
    with z hsmall hagree hball V hv
  exact hsmall V (hagree hball V hv)

end RemovableSingularityLean.FiniteGenus
