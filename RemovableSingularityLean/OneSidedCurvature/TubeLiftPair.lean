/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeGraphFlux
public import RemovableSingularityLean.OneSidedCurvature.TubeVerticalTransfer

/-!
# Transfer from a graph chart to an arbitrary immersed patch

§4. The horizontal coordinate relation is imposed on the
graph chart only. On the second chart the horizontal projection can
have arbitrary rank. Its area factor is the one in the lifted equation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter Topology LocalGeometry
open scoped ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : Plane)
local notation "B" => ball (0 : Plane)

theorem tube_lift_pair {r s R : ℝ} {a : Fin 2 → E3} {P : Plane → Plane}
    {X N X₀ N₀ : Plane → E3} {g u : Plane → ℝ} {W : Plane → E3 →L[ℝ] ℝ}
    (hs : 0 < s) (hsR : s < R)
    (hc₀ : ∀ x ∈ K R, ContDiffAt ℝ 2 X₀ x)
    (hi₀ : ∀ x ∈ K R, Function.Injective (D X₀ x))
    (hn₀ : ∀ x ∈ K R, ‖N₀ x‖ = 1)
    (ht₀ : ∀ x ∈ K R, ∀ i, ⟪N₀ x,D X₀ x (e i)⟫ = 0)
    (ha : ∀ x ∈ B R, ∀ i j, ⟪a i,D X₀ x (e j)⟫ = if i = j then 1 else 0)
    (hw : ContinuousOn W (B R)) (hg : ContinuousOn g (B R))
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      IntegrableOn (fun x => joArea X₀ x * (W x (svGrad X₀ φ x) - g x * φ x)) (B R) ∧
      (∫ x in B R, joArea X₀ x * (W x (svGrad X₀ φ x) - g x * φ x)) = 0)
    (hP : ∀ x ∈ K r, ContDiffAt ℝ 2 P x) (hmap : MapsTo P (K r) (K s))
    (hc : ∀ x ∈ K r, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K r, Function.Injective (D X x))
    (hN : ContinuousOn N (K r)) (hn : ∀ x ∈ K r, ‖N x‖ = 1)
    (ht : ∀ x ∈ K r, ∀ i, ⟪N x,D X x (e i)⟫ = 0)
    (hbase : ∀ x ∈ B r, ∀ i j, tubeMinor P x i j = ⟪a i,D X x (e j)⟫)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ B r) :
    let E := tubeCross (a 0) (a 1)
    let Y := tubeGraphFlux X₀ N₀ W
    (∫ x in B r, joArea X x * ⟪svGrad X u x,tubeLiftFlux (N x) E (Y (P x))⟫) =
      ∫ x in B r, joArea X x * u x * ⟪N x,E⟫ * (joArea X₀ (P x) * g (P x)) := by
  intro E Y
  let z := fun i y => joArea X₀ y * W y (joDual X₀ i y)
  have hρ : ContinuousOn (joArea X₀) (B R) := fun x hx =>
    (jo_area_smooth (hc₀ x (ball_subset_closedBall hx))
      (hi₀ x (ball_subset_closedBall hx))).continuousAt.continuousWithinAt
  have hz (i) : ContinuousOn (z i) (B R) := by
    refine hρ.mul (hw.clm_apply ?_)
    intro x hx
    have hm := ball_subset_closedBall hx
    exact ((jo_dual (hc₀ x hm) (hi₀ x hm) (ht₀ x hm)).1 i).continuousAt.continuousWithinAt
  refine tube_lift_weak hs hsR hz (hρ.mul hg) ?_ hP hmap hc hi hN hn ht hbase ?_ hu hk htu
  · exact fun _ hφ hcφ htφ => tube_graph_weak hc₀ hi₀ hg h hφ hcφ htφ
  intro y hy i
  have hm := ball_subset_closedBall hy
  exact tube_graph_coordinate (hc₀ y hm) (hi₀ y hm) (hn₀ y hm) (ht₀ y hm) (ha y hy) W i

end RemovableSingularityLean.OneSidedCurvature
