/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffSource
import RemovableSingularityLean.LocalGeometry.JOTranslatePoint
import RemovableSingularityLean.LocalGeometry.JOTranslateGradient
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral
import Mathlib.Tactic.Ring

/-!
# Divergence-form Jacobi equation for translations

§4. Integrate the difference of the two continuous
divergences. The commutator formula in JOTranslatePoint cancels
the third derivatives with those in the spatial flux identity.
No extra assumption on measurability of chart frames is used.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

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

theorem tube_aff_translation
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
    (a : E3) (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let R := fun x => ρ x * (joP F (Z x) (svGrad X u x) (A x a) +
      tubeAffC F a (Z x) (svGrad X u x) - u x *
        (joQ F (Z x) (f x) (fun i => A x (f x i)) * ⟪a,N x⟫ +
          tubeAffLower F a (Z x) (A x) (f x)))
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  intro R
  let H := fun x => ρ x * (tubeAffC F a (Z x) (svGrad X u x) -
    u x * (joR F (Z x) (f x) (fun i => A x (f x i)) a + tubeAffLower F a (Z x) (A x) (f x)))
  let W := fun x => ρ x * u x * (joQ F (Z x) (f x) (fun i => A x (f x i)) * ⟪a,N x⟫ -
    joR F (Z x) (f x) (fun i => A x (f x i)) a) -
    ρ x * ∑ i, D u x (b i) * joP F (Z x) (joDual X i x) (A x a)
  have ht' x hx i := ht x hx (b i)
  let G := fun j x => joWeight X a u j x * joH F (X x, N x)
  let U := fun j i x => joWeight X a u j x • joP F (X x, N x) (joDual X i x)
  have hc' x hx := jo_fields_smooth (hc x hx) (hi x hx) (ht' x hx) (hN x hx) (hg x hx)
  have hw x hx := jo_weight_smooth (hc x hx) (hi x hx) (ht' x hx) a hu
  have hW : IntegrableOn W Disk ∧ (∫ x in Disk, W x) = 0 := by
    refine sv_weighted_divergence (V := U) (G := G) ?_ ?_ hN ?_
    · intro j i
      have hu : tsupport (U j i) ⊆ tsupport u := by
        refine closure_mono fun x hx h => hx ?_
        simp [U, joWeight, h]
      exact ⟨fun x hx => (hw x hx j).smul ((hc' x hx).2 i),
        hcu.of_isClosed_subset (isClosed_tsupport _) hu, hu.trans htu⟩
    · intro j
      have hv : tsupport (G j) ⊆ tsupport u := by
        refine closure_mono fun x hx h => hx ?_
        simp [G, joWeight, h]
      exact ⟨fun x hx => (hw x hx j).mul (hc' x hx).1,
        hcu.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htu⟩
    · intro x hx
      obtain ⟨hT, hA, hz, hf, htf, hS⟩ := hshape x hx
      have h := ball_subset_closedBall hx
      have he := isOpen_ball.eventually_mem hx
      exact jo_translate_point (hc x h) (he.mono fun y hy => hi y (ball_subset_closedBall hy))
        (hN x h) (hn x h) (he.mono fun y hy => ht' y (ball_subset_closedBall hy)) (hg x h)
        (hh x hx) hT hA hz hf htf hS a hu

  have hH : IntegrableOn H Disk ∧ (∫ x in Disk, H x) = 0 :=
    tube_aff_source hc hi hN hn ht hg hh hshape a hu hcu htu
  have he : R = fun x => H x - W x := by
    funext x
    simp only [R,H,W,svGrad,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [he,integral_sub hH.1 hW.1,hH.2,hW.2,sub_zero]
  exact ⟨hH.1.sub hW.1,rfl⟩

end RemovableSingularityLean.OneSidedCurvature
