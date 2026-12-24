/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.JOAreaBase
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orientation on a single immersed disk

§4. The ordered coordinate vectors determine a normal with
length equal to the area density. Its pairing with a continuous unit
normal cannot change sign on the disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric WithLp Matrix LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ

/-- Cross product in the ambient Euclidean space. -/
@[expose] noncomputable def tubeCross (a b : E3) : E3 :=
  toLp 2 (ofLp a ⨯₃ ofLp b)

theorem tubeCross_norm_sq (a b : E3) :
    ‖tubeCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a,b⟫ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, tubeCross, cross_dot_cross, dotProduct_comm (ofLp a) (ofLp b), sq]

/-- The cross product as a continuous bilinear map. -/
@[expose] noncomputable def tubeCrossL : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  let L : E3 →ₗ[ℝ] E3 →ₗ[ℝ] E3 := LinearMap.mk₂ ℝ tubeCross
    (fun a b c => congrArg (toLp 2) (crossProduct.map_add₂ (ofLp a) (ofLp b) (ofLp c)))
    (fun k a b => congrArg (toLp 2) (crossProduct.map_smul₂ k (ofLp a) (ofLp b)))
    (fun a b c => congrArg (toLp 2) (map_add (crossProduct (ofLp a)) (ofLp b) (ofLp c)))
    (fun k a b => congrArg (toLp 2) (map_smul (crossProduct (ofLp a)) k (ofLp b)))
  L.mkContinuous₂ 1 fun a b => by
    rw [one_mul]
    change ‖tubeCross a b‖ ≤ ‖a‖ * ‖b‖
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [tubeCross_norm_sq, mul_pow]
    exact sub_le_self _ (sq_nonneg _)

theorem tubeCrossL_apply (a b : E3) : tubeCrossL a b = tubeCross a b := rfl

theorem tubeCross_cross (a b c : E3) :
    tubeCross a (tubeCross b c) = ⟪a,c⟫ • b - ⟪a,b⟫ • c := by
  simp only [tubeCross, ofLp_toLp, cross_cross_eq_smul_sub_smul', toLp_sub, toLp_smul,
    toLp_ofLp, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm (ofLp a) (ofLp c)]

private theorem tube_cross_normal {a b n : E3}
    (hn : ‖n‖ = 1) (ha : ⟪n,a⟫ = 0) (hb : ⟪n,b⟫ = 0) :
    tubeCross a b = ⟪n,tubeCross a b⟫ • n := by
  have h : tubeCross n (tubeCross a b) = 0 := by
    rw [tubeCross_cross, ha, hb, zero_smul, zero_smul, sub_self]
  have h' := tubeCross_cross n n (tubeCross a b)
  rw [h, ← tubeCrossL_apply, map_zero, real_inner_self_eq_norm_sq, hn, one_pow, one_smul] at h'
  exact (sub_eq_zero.mp h'.symm).symm

/-- A continuous unit normal on the closed chart disk agrees with the
area-normalized coordinate cross product up to one constant sign. -/
theorem tube_orientation {r : ℝ} {X N : Plane → E3}
    (hc : ∀ x ∈ K r, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K r, Function.Injective (D X x))
    (hN : ContinuousOn N (K r)) (hn : ∀ x ∈ K r, ‖N x‖ = 1)
    (ht : ∀ x ∈ K r, ∀ i, ⟪N x,D X x (e i)⟫ = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ K r,
      tubeCross (D X x (e 0)) (D X x (e 1)) = (σ * joArea X x) • N x := by
  let T := fun i x => D X x (e i)
  let C := fun x => tubeCross (T 0 x) (T 1 x)
  let a := fun x => ⟪N x,C x⟫
  have hd (i) : ContinuousOn (T i) (K r) := by
    intro x hx
    exact (((hc x hx).fderiv_right (m := 1) (by decide)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hC : ContinuousOn C (K r) :=
    (tubeCrossL.continuous.comp_continuousOn (hd 0)).clm_apply (hd 1)
  have ha : ContinuousOn a (K r) := hN.inner hC
  have he (x) (hx : x ∈ K r) : C x = a x • N x :=
    tube_cross_normal (hn x hx) (ht x hx 0) (ht x hx 1)
  have hlen (x) (hx : x ∈ K r) : |a x| = joArea X x := by
    have hu : ‖C x‖ = joArea X x := by
      apply (sq_eq_sq₀ (norm_nonneg _) (gapJac_nonneg X x)).mp
      change ‖tubeCross (T 0 x) (T 1 x)‖ ^ 2 = _
      rw [tubeCross_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        sq (joArea X x), jo_area_square, sq]
    rwa [he x hx, norm_smul, hn x hx, Real.norm_eq_abs, mul_one] at hu
  by_cases hp : ∀ x ∈ K r, 0 ≤ a x
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    rw [one_mul, ← hlen x hx, abs_of_nonneg (hp x hx)]
    exact he x hx
  push Not at hp
  obtain ⟨y,hy,hy'⟩ := hp
  refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
  have hx' : a x < 0 := by
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := (convex_closedBall _ _).isPreconnected.intermediate_value
      hy hx ha (show (0 : ℝ) ∈ Icc (a y) (a x) from ⟨hy'.le,h⟩)
    have hpos : 0 < |a z| := (hlen z hz).symm ▸ gapJac_pos (hi z hz)
    exact (abs_pos.mp hpos) hz'
  rw [neg_one_mul, ← hlen x hx, abs_of_neg hx', neg_neg]
  exact he x hx

end RemovableSingularityLean.OneSidedCurvature
