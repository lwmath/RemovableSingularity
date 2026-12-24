/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubePiolaLimit
public import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
public import RemovableSingularityLean.LocalGeometry.SVLipBase
import RemovableSingularityLean.LocalGeometry.JOAreaDual
import Mathlib.Tactic.Ring

/-!
# Vertical transfer of the reference divergence

§4. Write the signed horizontal cofactor in the reciprocal
chart frame. The orientation factor is constant on the disk. It cancels
from both sides, even where the horizontal projection has rank below two.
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

@[expose] noncomputable def tubeLiftFlux (n E Y : E3) : E3 :=
  ⟪n,E⟫ • Y - ⟪n,Y⟫ • E

variable {X N : Plane → E3} {P : Plane → Plane} {x : Plane}
    {a : Fin 2 → E3} {Y : Plane → E3} {z : Fin 2 → Plane → ℝ} {σ : ℝ}

private theorem tube_lift_point (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x,D X x (e i)⟫ = 0)
    (ho : tubeCross (D X x (e 0)) (D X x (e 1)) = (σ * joArea X x) • N x)
    (hP : ∀ i j, tubeMinor P x i j = ⟪a i,D X x (e j)⟫)
    (hz : ∀ i, z i (P x) = ⟪a i,Y (P x)⟫) (u : Plane → ℝ) :
    let E := tubeCross (a 0) (a 1)
    tubeDet P x = σ * joArea X x * ⟪N x,E⟫ ∧
    (∑ i, D u x (e i) * tubeAdj P x (fun j => z j (P x)) i) =
      σ * (joArea X x * ⟪svGrad X u x,tubeLiftFlux (N x) E (Y (P x))⟫) := by
  intro E
  let T := fun i => D X x (e i)
  constructor
  · have hh := tube_cross_pair (a 0) (a 1) (D X x (e 0)) (D X x (e 1))
    rw [ho,real_inner_smul_left] at hh
    simp only [tubeDet,hP]
    exact hh.symm
  have he : (σ * joArea X x) • tubeLiftFlux (N x) E (Y (P x)) =
      tubeAdj P x (fun j => z j (P x)) 0 • T 0 + tubeAdj P x (fun j => z j (P x)) 1 • T 1 := by
    have hh := tube_cross_identity (a 0) (a 1) (D X x (e 0)) (D X x (e 1)) (Y (P x))
    dsimp only at hh
    rw [ho,real_inner_smul_left,real_inner_smul_left] at hh
    simp only [tubeLiftFlux,smul_sub,smul_smul,E,tubeAdj,hP,hz,ite_true,one_ne_zero,
      ite_false,T]
    simpa only [mul_comm (⟪a 0,Y (P x)⟫),mul_comm (⟪a 1,Y (P x)⟫)] using hh
  have hd := (jo_dual hc hi ht).2.2
  rw [← mul_assoc,← real_inner_smul_right,he]
  simp only [svGrad,Fin.sum_univ_two,T,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hd]
  norm_num
  ring

theorem tube_lift_weak {r s R : ℝ} {g u : Plane → ℝ} (hs : 0 < s) (hsR : s < R)
    (hz : ∀ i, ContinuousOn (z i) (B R)) (hg : ContinuousOn g (B R))
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ y in B R, ∑ i, D φ y (e i) * z i y) = ∫ y in B R, φ y * g y)
    (hP : ∀ x ∈ K r, ContDiffAt ℝ 2 P x) (hmap : MapsTo P (K r) (K s))
    (hc : ∀ x ∈ K r, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K r, Function.Injective (D X x))
    (hN : ContinuousOn N (K r)) (hn : ∀ x ∈ K r, ‖N x‖ = 1)
    (ht : ∀ x ∈ K r, ∀ i, ⟪N x,D X x (e i)⟫ = 0)
    (hbase : ∀ x ∈ B r, ∀ i j, tubeMinor P x i j = ⟪a i,D X x (e j)⟫)
    (hfield : ∀ y ∈ B R, ∀ i, z i y = ⟪a i,Y y⟫)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ B r) :
    let E := tubeCross (a 0) (a 1)
    (∫ x in B r, joArea X x * ⟪svGrad X u x,tubeLiftFlux (N x) E (Y (P x))⟫) =
      ∫ x in B r, joArea X x * u x * ⟪N x,E⟫ * g (P x) := by
  intro E
  obtain ⟨σ,hσ,ho⟩ := tube_orientation hc hi hN hn ht
  have hσ' : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  have he x (hx : x ∈ B r) :=
    tube_lift_point (hc x (ball_subset_closedBall hx)) (hi x (ball_subset_closedBall hx))
      (ht x (ball_subset_closedBall hx)) (ho x (ball_subset_closedBall hx)) (hbase x hx)
      (hfield (P x) (closedBall_subset_ball hsR (hmap (ball_subset_closedBall hx)))) u
  apply mul_left_cancel₀ hσ'
  rw [← integral_const_mul,← integral_const_mul]
  refine Eq.trans (setIntegral_congr_fun measurableSet_ball (fun x hx => (he x hx).2.symm))
    ((tube_piola_weak hs hsR hz hg h hP hmap hu hk htu).trans ?_)
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [(he x hx).1]
  unfold E
  ring

end RemovableSingularityLean.OneSidedCurvature
