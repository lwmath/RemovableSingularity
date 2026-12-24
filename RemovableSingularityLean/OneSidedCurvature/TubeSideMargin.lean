/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-!
# Uniform interior margin in a disk tube

§4. A horizontal margin of three times the cutoff
radius and a vertical margin of five times that radius suffice.
The compact set comes from the actual surface in the smaller disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric RemovalCriteria
open scoped RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_margin {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {S : Set E3}
    {r b s a : ℝ} {e : E3} {w : E3 → ℝ} (he : ‖e‖ = 1)
    (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ z ∈ ball p s, ContDiffAt ℝ 2 w (i z))
    (hd : ∀ z ∈ ball p s, ‖fderiv ℝ w (i z)‖ ≤ 1)
    (hb : 0 < b) (hs : r + 3*b ≤ s) (ha : 5*b ≤ a) :
    let P := i.toContinuousLinearMap.adjoint
    let h := graphHeight e w
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < a}
    S ⊆ U → U ⊆ ball 0 (1/4) → (∀ y ∈ S, |h y| ≤ b) →
    ∃ K : Set E3, IsCompact K ∧ cthickening b K ⊆ U ∩ ball 0 (1/4) ∧
      ∀ y ∈ S, P y ∈ ball p (r + b) → y ∈ K := by
  intro P h U hsu hu hh
  let T := {y ∈ S | P y ∈ ball p (r + b)}
  have ht : T ⊆ ball 0 (1/4) := fun _ hy => hu (hsu hy.1)
  refine ⟨closure T,(isBounded_ball.subset ht).isCompact_closure,?_,
    fun y hy hy' => subset_closure (show y ∈ T from ⟨hy,hy'⟩)⟩
  rw [cthickening_closure]
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (by linarith : 0 < 2*b) (by linarith) T hx)
  have hp (z) (hz : z ∈ closedBall y (2*b)) : P z ∈ ball p s := by
    have hl : dist (P z) (P y) ≤ dist z y := by
      simpa only [NNReal.coe_one,one_mul] using (white_projection_lipschitz i).dist_le_mul z y
    apply mem_ball.mpr
    exact (dist_triangle _ (P y) _).trans_lt
      ((add_lt_add_of_le_of_lt (hl.trans (mem_closedBall.mp hz))
        (mem_ball.mp hy.2)).trans_le (by linarith only [hs]))
  have hj (z) (hz : z ∈ closedBall y (2*b)) :
      ContDiffAt ℝ 2 h z ∧ ‖fderiv ℝ h z‖ ≤ 2 := by
    have hw' := hw _ (hp z hz)
    have hd' := hd _ (hp z hz)
    rw [show i (P z) = _ from white_projection_split he hi z] at hw' hd'
    have hjet := graphHeight_jet_bounds he hw' hd' le_rfl
    exact ⟨hjet.1,hjet.2.1⟩
  have hx' : x ∈ closedBall y (2*b) := mem_closedBall.mpr hxy.le
  have hdif := (convex_closedBall y (2*b)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hj z hz).1.differentiableAt (by decide)) (fun z hz => (hj z hz).2)
    (mem_closedBall_self (by linarith only [hb])) hx'
  rw [Real.norm_eq_abs,← dist_eq_norm] at hdif
  have hhx : |h x| < a := by
    linarith only [(abs_sub_abs_le_abs_sub (h x) (h y)).trans hdif,hh y hy.1,hxy,ha]
  have hxU : x ∈ U := ⟨hp x hx',hhx⟩
  exact ⟨hxU,hu hxU⟩

end RemovableSingularityLean.OneSidedCurvature
