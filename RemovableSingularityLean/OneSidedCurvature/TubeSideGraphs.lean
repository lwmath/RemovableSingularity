/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabGraphs
import RemovableSingularityLean.OneSidedCurvature.TubeSideDomain
import RemovableSingularityLean.OneSidedCurvature.TubeSideMargin
import RemovableSingularityLean.OneSidedCurvature.TubeSideNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Whole graphs in the open disk tube

§4. The smaller radius, outer radius and vertical
half-width are in units of ρ. Choose the exponential constant and
relative slab threshold before the integrand, scale, plane, center,
reference graph and surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

open RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_graphs {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {R s a : ℝ} (hR : 0 < R) (hrs : R < s) (hs₁ : s ≤ 1) (ha : 0 < a) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {ρ : ℝ} {S : Set E3} {e : E3} {w : E3 → ℝ} {ε : ℝ},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p (ρ * R)
      let V := ball p (ρ * s)
      let U := {x : E3 | P x ∈ V ∧ |h x| < ρ * a}
      ρ ∈ Ioc (0 : ℝ) 1 → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      U ⊆ ball 0 (1/4) →
      (∀ z ∈ V, ContDiffAt ℝ 2 w (i z)) →
      (∀ z ∈ V, ‖fderiv ℝ w (i z)‖ ≤ 1) →
      (∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ w) (i z)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      ε ∈ Ioc (0 : ℝ) d → (∀ x ∈ S, |h x| ≤ ρ * ε) →
      μ S ≤ E (ρ ^ 2 * Real.exp (c / Real.sqrt ε)) →
      let G := {y ∈ S | tubeTilt S e w y < 1 / 8}
      IsOpen U ∧ {x ∈ S | P x ∈ D} ⊆ tubeSlabWhole G P D := by
  let b := min ((s - R)/3) (a/5)
  have hb₀ : 0 < b := lt_min (div_pos (sub_pos.mpr hrs) (by norm_num)) (by positivity)
  have hbs : R + 3*b ≤ s := by linarith only [show b ≤ (s - R)/3 from min_le_left _ _]
  have hba : 5*b ≤ a := by linarith only [show b ≤ a/5 from min_le_right _ _]
  obtain ⟨c,d,hc,hd₀,hgraph⟩ := tube_slab_graphs_scale_uniform hΛ hl hL hJ₀ hR hb₀
  refine ⟨c,min d b,hc,lt_min hd₀ hb₀,?_⟩
  intro F hb hh hf hell hjoint
    i p ρ S e w ε h P D V U hρ he hi hu hw hd hm href hs hp hstat hstable hε hheight hμ G
  have hr := hρ.1
  obtain ⟨ho,hsc,hfoot⟩ := tube_side_domain he hi (mul_pos hr (hR.trans hrs)) (mul_pos hr ha) hw
  obtain ⟨N,_,hN,hn⟩ := tube_side_normal hs hp ho
  have hb' : ρ * R + 3 * (ρ * b) ≤ ρ * s := by
    linarith only [mul_le_mul_of_nonneg_left hbs hr.le]
  have ha' : 5 * (ρ * b) ≤ ρ * a := by
    linarith only [mul_le_mul_of_nonneg_left hba hr.le]
  obtain ⟨K,hk,hth,hk'⟩ := tube_side_margin he hi hw hd (mul_pos hr hb₀) hb' ha' hp.1 hu
    (fun y hy => (hheight y hy).trans (mul_le_mul_of_nonneg_left (le_min_iff.mp hε.2).2 hr.le))
  have hdisk : ball p (ρ * R + ρ * b) ⊆ ball p ρ := by
    apply ball_subset_ball
    rw [← mul_add]
    exact mul_le_of_le_one_right hr.le (by linarith only [hbs,hs₁,hb₀])
  have hu' : U ⊆ closedBall 0 (1/2) :=
    hu.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have ht (x) : i (P x) = x - ⟪e,x⟫ • e := white_projection_split he hi x
  refine ⟨ho,hgraph hb hh hf hell hjoint hi ho hu' he ?_ ?_ ?_ href hs hp hstat hstable
    (fun _ _ _ _ => ⟨N,hN.mono inter_subset_left,fun y hy => hn y hy.1⟩)
    (fun y hy => hfoot y (hp.1 hy)) hρ hk hth hdisk hk'
    ⟨hε.1,(le_min_iff.mp hε.2).1⟩ hheight hμ⟩
  · intro x hx
    rw [← ht x]
    exact hw _ hx.1
  · intro x hx
    rw [← ht x]
    exact hd _ hx.1
  · intro x hx
    rw [← ht x]
    exact hm _ hx.1

end RemovableSingularityLean.OneSidedCurvature
