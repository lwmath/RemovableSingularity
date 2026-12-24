/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabSheets
import RemovableSingularityLean.OneSidedCurvature.TubeSlabPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intervening sheets under polynomial area growth

§4. Use ρ as the fourth root of the outer height
parameter. The physical slab has thickness Hρ², so its relative
thickness is Hρ. For every fixed polynomial area bound all fibers
over the inner disk are parametrized by the finite central fiber.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_intervening {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {R b C H : ℝ} (hR : 0 < R) (hb₀ : 0 < b) (hsum : R + b ≤ 1)
    (hC : 0 < C) (hH : 0 < H) (β : ℝ) :
    ∃ δ ∈ Ioc (0 : ℝ) 1,
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {ρ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p (ρ * R)
      let A := {x ∈ S | P x = p}
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ρ ∈ Ioc (0 : ℝ) δ → IsCompact K → cthickening (ρ * b) K ⊆ U ∩ ball 0 (1 / 4) →
      (∀ y ∈ S, P y ∈ ball p (ρ * R + ρ * b) → y ∈ K) →
      (∀ x ∈ S, |h x| ≤ H * ρ ^ 2) → μ S ≤ E (C * ρ ^ (-β)) →
      A.Finite ∧ ∃ v : E3 → Plane → E3,
        (∀ a ∈ A, ∀ y ∈ D, v a y ∈ S ∧ P (v a y) = y) ∧
        ∀ y ∈ D, ∀ x ∈ S, P x = y → ∃! a, a ∈ A ∧ v a y = x := by
  obtain ⟨c,a,hc,ha,hgraph⟩ := tube_slab_graphs_scale_uniform hΛ hl hL hJ₀ hR hb₀
  obtain ⟨δ,hδ,hpoly⟩ := tube_slab_polynomial hc ha hC hH β
  refine ⟨δ,hδ,?_⟩
  intro F hb hh hf hell hjoint
    i p ρ S U e w K h P D A hi ho hu he hw hd hm href hs hp hstat hstable hor
    hfoot hρ hk hth hcover hheight hμ
  have hr := hρ.1
  obtain ⟨hε,harea⟩ := hpoly ρ hρ
  have hD : ball p (ρ * R + ρ * b) ⊆ ball p ρ := by
    rw [← mul_add]
    exact ball_subset_ball (mul_le_of_le_one_right hr.le hsum)
  have hg := hgraph hb hh hf hell hjoint hi ho hu he hw hd hm href hs hp hstat hstable hor hfoot
    ⟨hr,hρ.2.trans hδ.2⟩ hk hth hD hcover hε
    (fun x hx => (hheight x hx).trans_eq (by ring)) (hμ.trans (ENNReal.ofReal_le_ofReal harea))
  obtain ⟨hfin,v,_,hreg,hcov,_⟩ := tube_slab_sheets hs he hi (fun y hy => hw _ (hp.1 hy))
    (fun y hy => hd _ (hp.1 hy)) (mul_pos hr hR) (hμ.trans_lt ENNReal.ofReal_lt_top) hg
  exact ⟨hfin,v,fun a' ha' y hy => ⟨(hreg a' ha' y hy).1,(hreg a' ha' y hy).2.1⟩,hcov⟩


end RemovableSingularityLean.OneSidedCurvature
