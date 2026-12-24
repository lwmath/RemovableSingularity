/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffTranslation
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.LocalGeometry.JOTranslateGradient
import RemovableSingularityLean.LocalGeometry.SVWeightedProduct
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Ring

/-!
# Jacobi product rule for a weighted normal component

§4. Apply the translation equation to the product
of the scalar coefficient and the test. The flux is represented
by its action on tangent vectors.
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

@[expose] noncomputable def tubeAffZ (F : E3 → E3 → ℝ) (z : E3 × E3)
    (a : E3) (c : ℝ) (t : E3) : E3 →L[ℝ] ℝ :=
  ⟪a,z.2⟫ • joP F z t - c • (tubeAffC F a z).comp (svProj z.2)

@[expose] noncomputable def tubeAffG (F : E3 → E3 → ℝ) (z : E3 × E3)
    (A : E3 →L[ℝ] E3) (f : Fin 2 → E3) (a : E3) (c : ℝ) (t : E3) : ℝ :=
  joP F z t (A a) + tubeAffC F a z t - c * tubeAffLower F a z A f

theorem tube_aff_product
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
    (a : E3) {c : Plane → ℝ} (hc' : ∀ x ∈ Disk, ContDiffAt ℝ 1 c x)
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let v := c * (fun y => ⟪a,N y⟫)
    let R := fun x => ρ x * (joP F (Z x) (svGrad X v x) (svGrad X u x) -
      joQ F (Z x) (f x) (fun i => A x (f x i)) * v x * u x -
      tubeAffZ F (Z x) a (c x) (svGrad X c x) (svGrad X u x) +
      tubeAffG F (Z x) (A x) (f x) a (c x) (svGrad X c x) * u x)
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  intro v R
  have htcu : tsupport (c * u) ⊆ tsupport u := by
    refine closure_mono fun x hx h => hx ?_
    simp [h]
  have hw : ContDiff ℝ 1 (c * u) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Disk
    · exact (hc' x hx).mul hu.contDiffAt
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (htu (htcu h))))
  obtain ⟨hi',hz'⟩ := tube_aff_translation hc hi hN hn ht hg hh hshape a hw
    (hcu.of_isClosed_subset (isClosed_tsupport _) htcu) (htcu.trans htu)
  suffices he : EqOn (fun x => ρ x * (joP F (Z x) (svGrad X (c * u) x) (A x a) +
      tubeAffC F a (Z x) (svGrad X (c * u) x) - (c * u) x *
        (joQ F (Z x) (f x) (fun i => A x (f x i)) * ⟪a,N x⟫ +
          tubeAffLower F a (Z x) (A x) (f x)))) R Disk from
    ⟨hi'.congr_fun he measurableSet_ball,
      (setIntegral_congr_fun measurableSet_ball he.symm).trans hz'⟩
  intro x hx
  have h := ball_subset_closedBall hx
  obtain ⟨hT,hA,hz,_⟩ := hshape x hx
  have ht' (i) := ht x h (b i)
  obtain ⟨_,hy,hd⟩ := jo_dual (hc x h) (hi x h) ht'
  have hu' : svProj (N x) (svGrad X u x) = svGrad X u x := by
    have ho : ⟪N x,svGrad X u x⟫ = 0 := by
      simp only [svGrad,inner_sum,real_inner_smul_right,hy,mul_zero,Finset.sum_const_zero]
    change svGrad X u x - ⟪N x,svGrad X u x⟫ • N x = _
    rw [ho,zero_smul,sub_zero]
  let m := fun y => ⟪a,N y⟫
  have hm : ContDiffAt ℝ 1 m x := contDiffAt_const.inner ℝ (hN x h)
  have he : svGrad X m x = A x a := by
    obtain ⟨han,hv⟩ := jo_translate_gradient (hN x h) hT hA hz a
    have hj (i j) : ⟪D X x (b i),joDual X j x⟫ = if i = j then 1 else 0 := by
      rw [real_inner_comm,hd]
      by_cases h : i = j <;> simp [h,eq_comm]
    have he := jo_dual_expand (hn x h) hy ht' hj (A x a)
    rw [real_inner_comm (A x a),han,zero_smul,sub_zero] at he
    unfold svGrad
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    rw [show D m x (b i) = _ from hv i,real_inner_comm]
  dsimp only [R,v,tubeAffG,tubeAffZ]
  rw [sv_grad_mul (hc' x hx) hu.contDiffAt,sv_grad_mul (hc' x hx) hm,he]
  simp only [map_add,map_smul,smul_eq_mul,Pi.mul_apply,sub_apply,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,hu']
  rw [joP_symmetric (hg x h) (A x a) (svGrad X u x)]
  ring

end RemovableSingularityLean.OneSidedCurvature
