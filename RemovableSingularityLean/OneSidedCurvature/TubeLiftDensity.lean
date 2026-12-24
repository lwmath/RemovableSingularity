/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLiftPair
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-!
# Integrable divergence correction

§4. The horizontal image stays in a smaller base disk.
Continuity there makes both transferred terms integrable on the patch.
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

theorem tube_lift_density {s R : ℝ} {a : Fin 2 → E3} {P : Plane → Plane}
    {X₀ N₀ : Plane → E3} {g : Plane → ℝ} {W : Plane → E3 →L[ℝ] ℝ}
    (hs : 0 < s) (hsR : s < R)
    (hc₀ : ∀ x ∈ closedBall 0 R, ContDiffAt ℝ 2 X₀ x)
    (hi₀ : ∀ x ∈ closedBall 0 R, Function.Injective (D X₀ x))
    (hN₀ : ContinuousOn N₀ (closedBall 0 R))
    (hn₀ : ∀ x ∈ closedBall 0 R, ‖N₀ x‖ = 1)
    (ht₀ : ∀ x ∈ closedBall 0 R, ∀ i, ⟪N₀ x,D X₀ x (b i)⟫ = 0)
    (ha : ∀ x ∈ ball 0 R, ∀ i j, ⟪a i,D X₀ x (b j)⟫ = if i = j then 1 else 0)
    (hw : ContinuousOn W (ball 0 R)) (hg : ContinuousOn g (ball 0 R))
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      IntegrableOn (fun x => joArea X₀ x * (W x (svGrad X₀ φ x) - g x * φ x)) (ball 0 R) ∧
      (∫ x in ball 0 R, joArea X₀ x * (W x (svGrad X₀ φ x) - g x * φ x)) = 0)
    (hP : ∀ x ∈ K, ContDiffAt ℝ 2 P x) (hmap : MapsTo P K (closedBall 0 s))
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ContinuousOn N K) (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hbase : ∀ x ∈ Disk, ∀ i j, tubeMinor P x i j = ⟪a i,D X x (b j)⟫)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let E := tubeCross (a 0) (a 1)
    let Y := tubeGraphFlux X₀ N₀ W
    let H := fun x => ρ x * (⟪svGrad X u x,tubeLiftFlux (N x) E (Y (P x))⟫ -
      u x * ⟪N x,E⟫ * (joArea X₀ (P x) * g (P x)))
    IntegrableOn H Disk ∧ (∫ x in Disk, H x) = 0 := by
  intro E Y H
  have hρ : ContinuousOn (joArea X) K := fun x hx =>
    (jo_area_smooth (hc x hx) (hi x hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn P K := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hm := hmap.mono_right (closedBall_subset_ball hsR)
  have hm' := hm.mono_right ball_subset_closedBall
  have hρ₀ : ContinuousOn (joArea X₀) (closedBall 0 R) := fun x hx =>
    (jo_area_smooth (hc₀ x hx) (hi₀ x hx)).continuousAt.continuousWithinAt
  have hY : ContinuousOn (Y ∘ P) K := by
    have hV := ((toDual ℝ E3).symm.continuous.comp_continuousOn (hw.comp hp hm))
    have hN' := hN₀.comp hp hm'
    exact (hρ₀.comp hp hm').smul (hV.sub ((hN'.inner (𝕜 := ℝ) hV).smul hN'))
  have hU : ContinuousOn (fun x => tubeLiftFlux (N x) E (Y (P x))) K :=
    have hE : ContinuousOn (fun _ => E) K := continuousOn_const
    ((hN.inner (𝕜 := ℝ) hE).smul hY).sub ((hN.inner (𝕜 := ℝ) hY).smul hE)
  have hgrad : ContinuousOn (svGrad X u) K := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hd := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := b i))
    refine hd.continuousOn.smul ?_
    exact fun x hx => ((jo_dual (hc x hx) (hi x hx) (ht x hx)).1 i).continuousAt.continuousWithinAt
  let L := fun x => ρ x * ⟪svGrad X u x,tubeLiftFlux (N x) E (Y (P x))⟫
  let Q := fun x => ρ x * u x * ⟪N x,E⟫ * (joArea X₀ (P x) * g (P x))
  have hint {v : Plane → ℝ} (hv : ContinuousOn v K) : IntegrableOn v Disk :=
    (hv.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have iL : IntegrableOn L Disk := hint (hρ.mul (hgrad.inner hU))
  have iQ : IntegrableOn Q Disk := hint (((hρ.mul hu.continuous.continuousOn).mul
    (hN.inner continuousOn_const)).mul ((hρ₀.comp hp hm').mul (hg.comp hp hm)))
  have he : H = fun x => L x - Q x := by
    funext x
    unfold H L Q
    ring
  rw [he,integral_sub iL iQ,sub_eq_zero]
  exact ⟨iL.sub iQ,tube_lift_pair hs hsR hc₀ hi₀ hn₀ ht₀ ha hw hg h hP hmap hc hi hN hn ht
    hbase hu hk htu⟩

end RemovableSingularityLean.OneSidedCurvature
