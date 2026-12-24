/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# An oriented graph chart at the vertical foot

§4. Choose horizontal coordinates oriented by the unit
vertical axis. Translating every horizontal point to height zero gives
a graph parametrization whose left inverse is horizontal projection.
This left inverse proves immersion without a slope restriction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Topology Filter WithLp Matrix LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : Plane)

variable {e x : E3} {w : E3 → ℝ} {U : Set E3}

/-- An oriented orthonormal frame in the horizontal plane. -/
theorem tube_aff_basis (he : ‖e‖ = 1) :
    ∃ a : Fin 2 → E3, Orthonormal ℝ a ∧ (∀ i, ⟪a i,e⟫ = 0) ∧
      tubeCross (a 0) (a 1) = e := by
  obtain ⟨b,hb,ht⟩ := jo_patch_frame he
  let u := b 0
  let v := tubeCross e u
  have hu : ‖u‖ = 1 := hb.1 0
  have heu : ⟪e,u⟫ = 0 := ht 0
  have hue : ⟪u,e⟫ = 0 := (real_inner_comm e u).trans heu
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [show v = tubeCross e u from rfl, tubeCross_norm_sq, he, hu, heu, one_pow, zero_pow
      (by decide : 2 ≠ 0), mul_one, sub_zero]
  have hve : ⟪v,e⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_self_cross _ _
  have hvu : ⟪v,u⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_cross_self _ _
  have huv : ⟪u,v⟫ = 0 := (real_inner_comm v u).trans hvu
  refine ⟨![u,v], orthonormal_iff_ite.mpr ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hu,hv,huv,hvu]
  · intro i
    fin_cases i <;> simp [hue,hve]
  · change tubeCross u (tubeCross e u) = e
    rw [tubeCross_cross, real_inner_self_eq_norm_sq, hu, one_pow, one_smul,
      hue, zero_smul, sub_zero]

/-- Around a vertical foot in the open set, the graph admits an
immersed closed chart disk with the stated global projection formulas. -/
theorem tube_aff_param (he : ‖e‖ = 1) (ho : IsOpen U)
    (hw : ∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e))
    (hx : x + (-graphHeight e w x) • e ∈ U) :
    ∃ (R : ℝ) (a : Fin 2 → E3) (X₀ : Plane → E3) (P : E3 → Plane),
      0 < R ∧ tubeCross (a 0) (a 1) = e ∧
      (∀ y ∈ K R, ContDiffAt ℝ 2 X₀ y) ∧
      (∀ y ∈ K R, Function.Injective (D X₀ y)) ∧ MapsTo X₀ (K R) U ∧
      (∀ y, graphHeight e w (X₀ y) = 0) ∧
      (∀ y i, ⟪a i,X₀ y-x⟫ = y i) ∧ ContDiff ℝ 2 P ∧ P x = 0 ∧
      ∀ z i, ⟪a i,z-x⟫ = P z i := by
  obtain ⟨a,ha,ht,hor⟩ := tube_aff_basis he
  let h := graphHeight e w
  let p := x + (-h x) • e
  let B := fun y : Plane => p + ∑ j, y j • a j
  let X₀ := fun y => B y + (-h (B y)) • e
  let P := fun z : E3 => (toLp 2 (fun i => ⟪a i,z-x⟫) : Plane)
  have hz (y) : h (X₀ y) = 0 :=
    (graphHeight_translate he w (B y) (-h (B y))).trans (add_neg_cancel _)
  have ha' (y : Plane) (i : Fin 2) : ⟪a i,X₀ y-x⟫ = y i := by
    simp only [X₀, B, p, inner_sub_right, inner_add_right, real_inner_smul_right,
      ht, mul_zero, add_zero, inner_sum, orthonormal_iff_ite.mp ha, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_sub_cancel_left]
  have hP : ContDiff ℝ 2 P := by
    refine (contDiff_piLp 2).mpr fun i => ?_
    exact contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hleft : P ∘ X₀ = id := by
    funext y
    ext i
    exact ha' y i
  have hcoord (i : Fin 2) : ContDiff ℝ 2 (fun y : Plane => y i) := contDiff_piLp_apply 2
  have hB : ContDiff ℝ 2 B :=
    contDiff_const.add (ContDiff.sum fun j _ => (hcoord j).smul_const (a j))
  have hB₀ : B 0 = p := by simp [B]
  have h₀ : h p = 0 := (graphHeight_translate he w x (-h x)).trans (add_neg_cancel _)
  have hX₀ : X₀ 0 ∈ U := by
    change B 0 + (-h (B 0)) • e ∈ U
    rwa [hB₀, h₀, neg_zero, zero_smul, add_zero]
  have hhp : ContDiffAt ℝ 2 h (B 0) := by
    rw [hB₀]
    let L := innerSL ℝ e
    let Q : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - L.smulRight e
    have hc : ContDiffAt ℝ 2 w (Q p) := hw p hx
    exact L.contDiff.contDiffAt.sub (hc.comp p Q.contDiff.contDiffAt)
  have hX : ContDiffAt ℝ 2 X₀ 0 :=
    hB.contDiffAt.add ((hhp.comp 0 hB.contDiffAt).neg.smul contDiffAt_const)
  have hnear : ∀ᶠ y in 𝓝 (0 : Plane), ContDiffAt ℝ 2 X₀ y ∧ X₀ y ∈ U :=
    (hX.eventually (by simp)).and (hX.continuousAt.eventually (ho.eventually_mem hX₀))
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨R,a,X₀,P,hR,hor,fun _ hy => (hsub hy).1,?_,fun _ hy => (hsub hy).2,
    hz,ha',hP,?_,fun _ _ => rfl⟩
  · intro y hy
    have hd := ((hP.differentiable (by decide) (X₀ y)).hasFDerivAt).comp y
      (((hsub hy).1.differentiableAt (by decide)).hasFDerivAt)
    rw [hleft] at hd
    have hc := hd.unique (hasFDerivAt_id y)
    exact Function.LeftInverse.injective (g := D P (X₀ y))
      (fun z => DFunLike.congr_fun hc z)
  · ext i
    change ⟪a i,x-x⟫ = 0
    rw [sub_self, inner_zero_right]

end RemovableSingularityLean.OneSidedCurvature
