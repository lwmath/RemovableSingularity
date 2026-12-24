/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffLift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Corrected weak equation in the two charts

§4. Use the same projected coordinate on both patches.
Subtract the lifted reference flux and the transported scalar term
before estimating the resulting pair. No inversion of the horizontal
differential occurs in this equation.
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

theorem tube_aff_equation {s R : ℝ} {a : Fin 2 → E3} {P : Plane → Plane}
    {X₀ N₀ : Plane → E3} {A₀ : Plane → E3 →L[ℝ] E3} {f₀ : Plane → Fin 2 → E3}
    {e : E3} {w : E3 → ℝ}
    (hs : 0 < s) (hsR : s < R)
    (hc₀ : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ 2 X₀ x)
    (hi₀ : ∀ x ∈ closedBall 0 R, Function.Injective (D X₀ x))
    (hN₀ : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ 1 N₀ x)
    (hn₀ : ∀ x ∈ closedBall 0 R, ‖N₀ x‖ = 1)
    (ht₀ : ∀ x ∈ closedBall 0 R, ∀ v, ⟪N₀ x, D X₀ x v⟫ = 0)
    (hg₀ : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ 3 (Function.uncurry F) (X₀ x,N₀ x))
    (hh₀ : ∀ x ∈ ball 0 R, ∀ᶠ y in 𝓝 (X₀ x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape₀ : ∀ x ∈ ball 0 R, (∀ i, A₀ x (D X₀ x (b i)) = D N₀ x (b i)) ∧
      (∀ v w, ⟪A₀ x v, w⟫ = ⟪v, A₀ x w⟫) ∧ A₀ x (N₀ x) = 0 ∧ Orthonormal ℝ (f₀ x) ∧
      (∀ i, ⟪N₀ x, f₀ x i⟫ = 0) ∧ joCurvature F (X₀ x,N₀ x) (f₀ x) (fun i => A₀ x (f₀ x i)) = 0)
    (hA₀ : ContinuousOn A₀ (ball 0 R))
    (he : ‖e‖ = 1) (ha : tubeCross (a 0) (a 1) = e)
    (horiz : ∀ x ∈ ball 0 R, ∀ i j, ⟪a i,D X₀ x (b j)⟫ = if i = j then 1 else 0)
    (hd : ∀ x ∈ ball 0 R, DifferentiableAt ℝ (graphHeight e w) (X₀ x))
    (hgraph : ∀ x ∈ ball 0 R, N₀ x = leafNormal (graphHeight e w) (X₀ x))
    (hP : ∀ x ∈ K, ContDiffAt ℝ 2 P x) (hmap : MapsTo P K (closedBall 0 s))
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ Disk, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape : ∀ x ∈ Disk, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (hbase : ∀ x ∈ Disk, ∀ i j, tubeMinor P x i j = ⟪a i,D X x (b j)⟫)
    (t : E3) (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let W := tubeChartZ F X₀ N₀ N₀ t
    let g := tubeChartG F X₀ N₀ N₀ A₀ f₀ t
    let lam := fun y => ‖gradient (graphHeight e w) (X₀ y)‖
    let Y := fun y => lam y • svProj (N₀ y) ((toDual ℝ E3).symm (W y))
    let m := N₀ ∘ P
    let v := fun y => ⟪t,svProj (m y) (N y)⟫
    let U := fun x => tubeLiftFlux (N x) e (Y (P x))
    let Z' := fun x => tubeChartZ F X N m t x - toDual ℝ E3 (U x)
    let g' := fun x => tubeChartG F X N m A f t x - ⟪N x,e⟫ * (lam (P x) * g (P x))
    let H := fun x => ρ x * (joP F (Z x) (svGrad X v x) (svGrad X u x) -
      joQ F (Z x) (f x) (fun i => A x (f x i)) * v x * u x -
      Z' x (svGrad X u x) + g' x * u x)
    IntegrableOn H Disk ∧ (∫ x in Disk, H x) = 0 := by
  intro W g lam Y m v U Z' g' H
  have hcN : ContinuousOn N K := fun x hx => (hN x hx).continuousAt.continuousWithinAt
  have hL := tube_aff_lift hs hsR hc₀ hi₀ hN₀ hn₀ ht₀ hg₀ hh₀ hshape₀ hA₀ he ha horiz hd
    hgraph hP hmap hc hi hcN hn (fun x hx i => ht x hx (b i)) hbase t hu hk htu
  have hfield (x) (hx : x ∈ Disk) :
      ContDiffAt ℝ 1 (fun y => svProj (m y) t) x := by
    have hm := closedBall_subset_ball hsR (hmap (ball_subset_closedBall hx))
    exact tube_aff_projection_smooth ((hN₀ _ (ball_subset_closedBall hm)).comp x
      ((hP x (ball_subset_closedBall hx)).of_le (by decide))) t
  have hM := tube_aff_moving hc hi hN hn ht hg hh hshape hfield hu hk htu
  let L := fun x => ρ x * (⟪svGrad X u x,U x⟫ - u x * ⟪N x,e⟫ * (lam (P x) * g (P x)))
  let M := fun x => ρ x * (joP F (Z x) (svGrad X v x) (svGrad X u x) -
    joQ F (Z x) (f x) (fun i => A x (f x i)) * v x * u x -
    tubeChartZ F X N m t x (svGrad X u x) + tubeChartG F X N m A f t x * u x)
  have heq : (fun y => ⟪svProj (m y) t,N y⟫) = v := funext fun _ => tube_proj_inner _ _ _
  have hM' : IntegrableOn M Disk ∧ (∫ x in Disk, M x) = 0 := by
    unfold M
    rw [← heq]
    exact hM
  have hL' : IntegrableOn L Disk ∧ (∫ x in Disk, L x) = 0 := hL
  have he' : H = fun x => M x + L x := by
    funext x
    unfold H M L Z' g'
    rw [sub_apply,toDual_apply_apply,real_inner_comm (svGrad X u x) (U x)]
    ring
  rw [he',integral_add hM'.1 hL'.1,hM'.2,hL'.2,zero_add]
  exact ⟨hM'.1.add hL'.1,rfl⟩

end RemovableSingularityLean.OneSidedCurvature
