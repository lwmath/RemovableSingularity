/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStartNormal
public import RemovableSingularityLean.LocalGeometry.TangentCosine
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Projection along a nearby starting normal

§5. The normal at the base point can be used as
projection direction throughout an intrinsic ball centered at
the full-turn endpoint. No ambient isolation of the terminal
sheet is required.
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

theorem flux_turn_ball_half (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    {x p : E3} (hx : x ∈ S ∩ V) (hp : p ∈ S)
    (h : D S x p < E (1/4*fluxRadius S P d k x)) :
    p ∈ S ∩ closedBall (0 : E3) (1/2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,_,hS,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 x hx
  have hm := (hS (subset_closure ⟨hp,h⟩)).2
  exact ⟨hp,ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2) (hK hm))⟩

theorem flux_turn_cosine (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {y n : E3} (hy : y ∈ S ∩ V) (hn : ‖n‖ = 1) (hny : ‖n - ν y‖ ≤ 1/128)
    {r : ℝ} (hr : 0 < r) (he : fluxRadius S P d k y = r) :
    ∀ q ∈ S, D S y q < E (1/512*r) → 31/32 ≤ tangentCosine S n q := by
  intro q hq hdist
  have hq' := flux_turn_ball_half hsel hK hy hq (hdist.trans_le
    (ENNReal.ofReal_le_ofReal (by rw [he]; linarith only [hr])))
  obtain ⟨_,hnq,hd⟩ := flux_start_normal hs hsel hK hν hy hq hr he
    (show (1:ℝ)/512 ∈ Ioc (0:ℝ) (1/8) by constructor <;> norm_num) hdist.le
  obtain ⟨g,hg,hmatch⟩ := flux_normal_chart hs hq (hν q hq').1 (hν q hq').2
  rw [tangentCosine_eq_local hs hq hg,← hmatch.self_of_nhdsWithin hq]
  have hu : ‖n - ν q‖ ≤ 1/64 :=
    (norm_sub_le_norm_sub_add_norm_sub n (ν y) (ν q)).trans
      (by linarith only [hny,hd])
  have hi := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_sub_sq_real,hn,hnq,real_inner_comm (ν q) n] at hi
  exact le_trans (by linarith only [hi]) (le_abs_self _)

end RemovableSingularityLean.IntrinsicFlux
