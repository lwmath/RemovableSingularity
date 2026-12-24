/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffReference
public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-!
# Horizontal coordinates of the reference flux

§4. In graph coordinates the reciprocal tangent is the
projection of the corresponding horizontal basis vector. The area
factor converts the projected covector into the lifted field Y.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry
open scoped RealInnerProductSpace

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "ρ" => joArea X

open MeasureTheory
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

/-- Vertical lift of the tangent vector dual to the reference flux. -/
@[expose] noncomputable def tubeGraphFlux (X N : Plane → E3)
    (W : Plane → E3 →L[ℝ] ℝ) (x : Plane) : E3 :=
  joArea X x • svProj (N x) ((toDual ℝ E3).symm (W x))

theorem tube_graph_coordinate {a : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (ha : ∀ i j, ⟪a i,D X x (b j)⟫ = if i = j then 1 else 0)
    (W : Plane → E3 →L[ℝ] ℝ) (i : Fin 2) :
    ρ x * W x (joDual X i x) = ⟪a i,tubeGraphFlux X N W x⟫ := by
  obtain ⟨_,hy,hd⟩ := jo_dual hc hi ht
  have hj (i j) : ⟪D X x (b i),joDual X j x⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm,hd]
    by_cases h : i = j <;> simp [h,eq_comm]
  have he : joDual X i x = svProj (N x) (a i) := by
    have h := jo_dual_expand hn hy ht hj (a i)
    have h' (j) : ⟪D X x (b j),a i⟫ = if i = j then 1 else 0 :=
      (real_inner_comm _ _).trans (ha i j)
    change joDual X i x = a i - ⟪N x,a i⟫ • N x
    simpa only [h',ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using h
  rw [tubeGraphFlux,real_inner_smul_right,← tube_proj_inner,← he,real_inner_comm]
  simp

theorem tube_graph_weak {W : Plane → E3 →L[ℝ] ℝ} {g : Plane → ℝ}
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hw : ContinuousOn g Disk)
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Disk →
      IntegrableOn (fun x => ρ x * (W x (svGrad X φ x) - g x * φ x)) Disk ∧
      (∫ x in Disk, ρ x * (W x (svGrad X φ x) - g x * φ x)) = 0)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (ht : tsupport u ⊆ Disk) :
    (∫ x in Disk, ∑ i, D u x (b i) * (ρ x * W x (joDual X i x))) =
      ∫ x in Disk, u x * (ρ x * g x) := by
  obtain ⟨hi',hz⟩ := h u hu hk ht
  have hρ : ContinuousOn (joArea X) Disk := fun x hx =>
    (jo_area_smooth (hc x (ball_subset_closedBall hx))
      (hi x (ball_subset_closedBall hx))).continuousAt.continuousWithinAt
  have hj : IntegrableOn (fun x => u x * (ρ x * g x)) Disk := by
    have hv : ContinuousOn (fun x => u x * (ρ x * g x)) Disk :=
      hu.continuous.continuousOn.mul (hρ.mul hw)
    refine ((hv.mono ht).integrableOn_compact hk.isCompact).of_forall_sdiff_eq_zero
      measurableSet_ball ?_
    exact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx.2]
  rw [← zero_add (∫ x in Disk, u x * (ρ x * g x)),← hz,← integral_add hi' hj]
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  simp only [svGrad,map_add,map_smul,smul_eq_mul,Fin.sum_univ_two]
  ring

end RemovableSingularityLean.OneSidedCurvature
