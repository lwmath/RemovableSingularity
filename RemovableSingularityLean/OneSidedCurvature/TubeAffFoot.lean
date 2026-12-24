/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffEquation
public import RemovableSingularityLean.OneSidedCurvature.WeightReference
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Vertical foot of the projected chart

§4. The two charts have the same horizontal coordinates
relative to one origin. This fixes the vertical offset and identifies
the reference normal, density and shape at the point of comparison.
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

theorem tube_aff_foot {a : Fin 2 → E3} {e p y z : E3} {w : E3 → ℝ}
    (he : ‖e‖ = 1) (ha : tubeCross (a 0) (a 1) = e)
    (hcoord : ∀ i, ⟪a i,y-p⟫ = ⟪a i,z-p⟫) (hz : graphHeight e w z = 0) :
    let h := graphHeight e w
    z = y + (-h y) • e ∧ leafNormal h z = leafNormal h y ∧
    ‖gradient h z‖ = ‖gradient h y‖ ∧ tubeReference e w z = tubeReference e w y := by
  intro h
  have ho (i) : ⟪a i,z-y⟫ = 0 := by
    have H := hcoord i
    rw [inner_sub_right,inner_sub_right] at H
    rw [inner_sub_right]
    linarith
  have hc := tube_cross_identity (a 0) (a 1) (a 0) (a 1) (z-y)
  dsimp only at hc
  rw [ha,real_inner_self_eq_norm_sq,he,one_pow,one_smul,ho,ho] at hc
  simp only [zero_mul,mul_zero,sub_zero,zero_smul,add_zero,sub_eq_zero] at hc
  let t := ⟪e,z-y⟫
  have heq : z = y + t • e := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hc
  have ht : t = -h y := by
    rw [heq,graphHeight_translate he] at hz
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have hg : gradient h z = gradient h y := by
    rw [heq,gradient,gradient,← fderiv_comp_add_right,
      show (fun v => h (v + t • e)) = fun v => h v + t from
        funext (fun v => graphHeight_translate he w v t), fderiv_add_const]
  exact ⟨ht ▸ heq, by unfold leafNormal; rw [hg], congrArg norm hg,
    heq.symm ▸ tubeReference_translate he w y t⟩

private theorem tube_aff_base {P : Plane → Plane} {a p : E3}
    (hX : DifferentiableAt ℝ X x) (hP : DifferentiableAt ℝ P x) (i j : Fin 2)
    (h : ∀ᶠ y in 𝓝 x, ⟪a,X y-p⟫ = P y i) :
    tubeMinor P x i j = ⟪a,D X x (b j)⟫ := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have heq : (fun y => ⟪a,X y-p⟫) =ᶠ[𝓝 x] L ∘ P := h
  have hd := congrArg (fun T : Plane →L[ℝ] ℝ => T (b j)) heq.fderiv_eq
  rw [fderiv_inner_apply ℝ (differentiableAt_const a) (hX.sub_const p),
    fderiv_const_apply,zero_apply,inner_zero_left,add_zero,
    fderiv_sub_const,fderiv_comp x L.differentiableAt hP,L.fderiv] at hd
  exact hd.symm

theorem tube_aff_graph {p : E3} {s R : ℝ} {a : Fin 2 → E3} {P : Plane → Plane}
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
    (hcoord₀ : ∀ x ∈ ball 0 R, ∀ i, ⟪a i,X₀ x-p⟫ = x i)
    (hz : ∀ x ∈ ball 0 R, graphHeight e w (X₀ x) = 0)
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
    (hcoord : ∀ x ∈ Disk, ∀ i, ⟪a i,X x-p⟫ = P x i)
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
    (∀ x ∈ Disk, X₀ (P x) = X x + (-graphHeight e w (X x)) • e ∧
      m x = leafNormal (graphHeight e w) (X x) ∧
      lam (P x) = ‖gradient (graphHeight e w) (X x)‖ ∧
      tubeReference e w (X₀ (P x)) = tubeReference e w (X x)) ∧
    IntegrableOn H Disk ∧ (∫ x in Disk, H x) = 0 := by
  intro W g lam Y m v U Z' g' H
  constructor
  · intro x hx
    have hm := closedBall_subset_ball hsR (hmap (ball_subset_closedBall hx))
    have h := tube_aff_foot he ha (fun i => (hcoord x hx i).trans (hcoord₀ _ hm i).symm)
      (hz _ hm)
    exact ⟨h.1,(hgraph _ hm).trans h.2.1,h.2.2⟩
  have horiz (x) (hx : x ∈ ball 0 R) (i j : Fin 2) :
      ⟪a i,D X₀ x (b j)⟫ = if i = j then 1 else 0 := by
    have hhx := tube_aff_base (p := p) (a := a i)
      ((hc₀ x (ball_subset_closedBall hx)).differentiableAt (by decide))
      (differentiableAt_id) i j
      ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono fun y hy => hcoord₀ y hy i)
    rw [← hhx]
    simp [tubeMinor,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  have hbase (x) (hx : x ∈ Disk) (i j : Fin 2) :
      tubeMinor P x i j = ⟪a i,D X x (b j)⟫ :=
    tube_aff_base (p := p) ((hc x (ball_subset_closedBall hx)).differentiableAt (by decide))
      ((hP x (ball_subset_closedBall hx)).differentiableAt (by decide)) i j
      ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono fun y hy => hcoord y hy i)
  exact tube_aff_equation hs hsR hc₀ hi₀ hN₀ hn₀ ht₀ hg₀ hh₀ hshape₀ hA₀ he ha horiz hd
    hgraph hP hmap hc hi hN hn ht hg hh hshape hbase t hu hk htu

end RemovableSingularityLean.OneSidedCurvature
