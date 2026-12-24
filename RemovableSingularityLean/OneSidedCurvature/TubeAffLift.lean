/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLiftDensity
public import RemovableSingularityLean.OneSidedCurvature.TubeGraphArea
import RemovableSingularityLean.OneSidedCurvature.TubeAffContinuity
import Mathlib.Tactic.Ring

/-!
# Lifting the actual reference Jacobi flux

§4. Use the equation of the projected component on
the reference graph. In horizontal coordinates its area density is
the gradient length of the graph height.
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

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Flux of the projection of a constant vector to the given planes. -/
@[expose] noncomputable def tubeChartZ (F : E3 → E3 → ℝ) (X N m : Plane → E3)
    (t : E3) (x : Plane) : E3 →L[ℝ] ℝ :=
  let c := fun j y => ⟪b₃ j,svProj (m y) t⟫
  ∑ j, tubeAffZ F (X x,N x) (b₃ j) (c j x) (svGrad X (c j) x)

/-- Scalar term in the same equation. -/
@[expose] noncomputable def tubeChartG (F : E3 → E3 → ℝ) (X N m : Plane → E3)
    (A : Plane → E3 →L[ℝ] E3) (f : Plane → Fin 2 → E3) (t : E3) (x : Plane) : ℝ :=
  let c := fun j y => ⟪b₃ j,svProj (m y) t⟫
  ∑ j, tubeAffG F (X x,N x) (A x) (f x) (b₃ j) (c j x) (svGrad X (c j) x)

theorem tube_aff_lift {s R : ℝ} {a : Fin 2 → E3} {P : Plane → Plane}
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
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ContinuousOn N K) (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hbase : ∀ x ∈ Disk, ∀ i j, tubeMinor P x i j = ⟪a i,D X x (b j)⟫)
    (t : E3) (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let W := tubeChartZ F X₀ N₀ N₀ t
    let g := tubeChartG F X₀ N₀ N₀ A₀ f₀ t
    let lam := fun y => ‖gradient (graphHeight e w) (X₀ y)‖
    let Y := fun y => lam y • svProj (N₀ y) ((toDual ℝ E3).symm (W y))
    let H := fun x => ρ x * (⟪svGrad X u x,tubeLiftFlux (N x) e (Y (P x))⟫ -
      u x * ⟪N x,e⟫ * (lam (P x) * g (P x)))
    IntegrableOn H Disk ∧ (∫ x in Disk, H x) = 0 := by
  intro W g lam Y H
  have hcN : ContinuousOn N₀ (closedBall 0 R) :=
    fun x hx => (hN₀ x hx).continuousAt.continuousWithinAt
  have hY (x) (hx : x ∈ ball (0 : Plane) R) :=
    tube_aff_projection_smooth (hN₀ x (ball_subset_closedBall hx)) t
  have hcont : ContinuousOn W (ball 0 R) ∧ ContinuousOn g (ball 0 R) :=
    tube_aff_continuous_frame hc₀ hi₀ hN₀ hn₀ ht₀ hg₀ hY hA₀ (f := f₀)
      (fun x hx => ⟨(hshape₀ x hx).2.2.2.1,(hshape₀ x hx).2.2.2.2.1⟩)
  have heq := tube_lift_density hs hsR hc₀ hi₀ hcN hn₀ (fun x hx i => ht₀ x hx (b i))
    horiz hcont.1 hcont.2 (fun _ => tube_aff_reference hc₀ hi₀ hN₀ hn₀ ht₀ hg₀ hh₀ hshape₀ t)
    hP hmap hc hi hN hn ht hbase hu hk htu
  have har (x) (hx : x ∈ Disk) : joArea X₀ (P x) = lam (P x) := by
    have hm := closedBall_subset_ball hsR (hmap (ball_subset_closedBall hx))
    have hm' := ball_subset_closedBall hm
    refine tube_graph_area (hc₀ _ hm') (hi₀ _ hm') he ha (horiz _ hm) (hd _ hm) ?_
    intro j
    rw [← hgraph _ hm]
    exact ht₀ _ hm' _
  let Y' := tubeGraphFlux X₀ N₀ W
  let L := fun x => ρ x * (⟪svGrad X u x,tubeLiftFlux (N x) (tubeCross (a 0) (a 1)) (Y' (P x))⟫ -
      u x * ⟪N x,tubeCross (a 0) (a 1)⟫ * (joArea X₀ (P x) * g (P x)))
  have he' : EqOn L H Disk := by
    intro x hx
    simp only [L,H,Y',tubeGraphFlux,Y,ha,har x hx]
  exact ⟨heq.1.congr_fun he' measurableSet_ball,
    (setIntegral_congr_fun measurableSet_ball he'.symm).trans heq.2⟩

end RemovableSingularityLean.OneSidedCurvature
