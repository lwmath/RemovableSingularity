/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBCoarse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First moment on an interior disk

§2. Cover the given disk at a single scale set by the
interior margin and apply the gradient energy estimate on each patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem graphbound_coarse_interior {r R ν K : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (v : Plane → ℝ),
      (∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball (0 : Plane) R, ‖fderiv ℝ v y‖ ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ w : Plane,
        ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball (0 : Plane) R,
        |∑ i, ∑ j, A y i j * fderiv ℝ (fderiv ℝ v) y (e i) (e j)| ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
        |A x i j - A y i j| ≤ K * dist x y) →
      ∀ i j, (∫ y in ball 0 r, |fderiv ℝ (fderiv ℝ v) y (e i) (e j)|) ≤ C := by
  obtain ⟨L, hL, hcoarse⟩ := graphbound_coarse hν hK
  let s := min r (min 1 ((R - r) / 2))
  have hs : 0 < s := lt_min hr (lt_min zero_lt_one (by linarith))
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsr : 2 * s + r ≤ R := by
    have h : s ≤ (R - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hcover : closedBall (0 : Plane) r ⊆ ⋃ x ∈ closedBall (0 : Plane) r, ball x s :=
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hs⟩
  obtain ⟨u, hu, hf, he⟩ := (isCompact_closedBall (0 : Plane) r).elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hcover
  let t := hf.toFinset
  have hut : (t : Set Plane) ⊆ closedBall (0 : Plane) r := by simpa [t] using hu
  have het : ball (0 : Plane) r ⊆ ⋃ x ∈ t, ball x s := by
    apply ball_subset_closedBall.trans
    simpa [t] using he
  have ht (x : Plane) (hx : x ∈ t) : ball x (2 * s) ⊆ ball (0 : Plane) R := by
    have := mem_closedBall.mp (hut hx)
    exact ball_subset_ball' (by linarith)
  refine ⟨(t.card : ℝ) * (L * s), by positivity, ?_⟩
  intro A v hv hd ha hell heq hl i j
  let f := fun y => |fderiv ℝ (fderiv ℝ v) y (e i) (e j)|
  have hi (x) (hx : x ∈ t) : IntegrableOn f (ball x s) := by
    have hc : ContinuousOn f (closedBall x s) := by
      intro y hy
      have h := hv y (ht x hx (closedBall_subset_ball (by linarith : s < 2 * s) hy))
      have h' := (h.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
      exact ((h'.continuousAt.clm_apply continuousAt_const).clm_apply
        continuousAt_const).abs.continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hloc (x) (hx : x ∈ t) : (∫ y in ball x s, f y) ≤ L * s := by
    have h := ht x hx
    have hx' := closedBall_subset_ball hrR (hut hx)
    exact (hcoarse x s hs hs1 A v (fun y hy => hv y (h hy)) (fun y hy => hd y (h hy))
      (fun y hy => ha y (h hy)) (fun y hy => hell y (h hy)) (fun y hy => heq y (h hy))
      (fun y hy => hl x hx' y (h hy))).1 i j
  calc
    _ ≤ ∫ y in ⋃ x ∈ t, ball x s, f y :=
      setIntegral_mono_set (integrableOn_finset_iUnion.mpr hi) (ae_of_all _ (fun y => abs_nonneg _))
        (ae_of_all _ het)
    _ ≤ ∑ x ∈ t, ∫ y in ball x s, f y :=
      graph_integral_union_le (fun y => abs_nonneg _) t (fun _ _ => measurableSet_ball) hi
    _ ≤ _ := by simpa [nsmul_eq_mul] using t.sum_le_card_nsmul _ (L * s) hloc

end RemovableSingularityLean.LocalGeometry
