/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallCurvatureJet
public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature of a rescaled wall graph

§4. The open graph image yields a regular local equation for
the original surface. Bound the three columns of the projected
normal derivative using the scalar Hessian in the unit disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem tube_wall_curvature_bound {S : Set E3} {x : E3} {h : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hc : ContDiffAt ℝ 2 h x)
    (hu : 1 ≤ ‖gradient h x‖) (hz : ∀ᶠ z in 𝓝 x, z ∈ S ↔ h z = 0) :
    gapBaseCurvature S x ≤ 2 * ‖D (gradient h) x‖ := by
  have hh : defines_surface_at 2 h S x := by
    refine ⟨hc.contMDiffAt,?_,hz⟩
    rw [mfderiv_eq_fderiv]
    intro he
    change D h x = 0 at he
    have hn := norm_pos_iff.mp (zero_lt_one.trans_le hu)
    exact hn (by rw [gradient,he,map_zero])
  let A := gapTangentialShape S (gapBaseNormal S x) x
  have ha : ‖A‖ ≤ ‖D (gradient h) x‖ := by
    have hm := (tube_shape_norm hc hu).2.2
    unfold A
    rcases tube_local_shape hs hx hh with ⟨_,he⟩|⟨_,he⟩
    · rw [he]; exact hm
    rw [he,norm_neg]
    exact hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [gapBaseCurvature,gapTangentialCurvature,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin 3, ‖D (gradient h) x‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [(b₃).norm_eq_one,mul_one] using A.le_of_opNorm_le ha (b₃ j)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      nlinarith only [sq_nonneg ‖D (gradient h) x‖]

theorem tube_wall_zero_set {S : Set E3} {e q : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {t : ℝ} {v : Plane → ℝ} (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (ht : 0 < t) :
    let g := fun y => q + t • (i y + v y • e)
    (∀ y ∈ ball 0 1, g y ∈ S ∧ g '' ball 0 1 ∈ 𝓝[S] (g y)) →
    ∀ y ∈ ball 0 1,
      let R := fun z => t⁻¹ • i.toContinuousLinearMap.adjoint (z - q)
      let h := fun z => ⟪e,z - q⟫ - t * v (R z)
      R (g y) = y ∧ ∀ᶠ z in 𝓝 (g y), z ∈ S ↔ h z = 0 := by
  intro g hg y hy
  let P := i.toContinuousLinearMap.adjoint
  let R := fun z => t⁻¹ • P (z - q)
  let h := fun z => ⟪e,z - q⟫ - t * v (R z)
  have ho (w) : ⟪e,i w⟫ = 0 := (hi _).mpr ⟨w,rfl⟩
  have hr (w) : R (g w) = w := by
    unfold R g
    rw [add_sub_cancel_left,map_smul,inv_smul_smul₀ ht.ne']
    apply i.injective
    rw [show i (P _) = _ from white_projection_split he hi _]
    simp [inner_add_right,ho,real_inner_smul_right,he]
  have hz (w) : h (g w) = 0 := by
    unfold h
    rw [hr]
    simp [g,inner_add_right,ho,real_inner_smul_right,he]
  have hR : Continuous R := by
    have hs : Continuous (fun z : E3 => z - q) := continuous_id.sub continuous_const
    exact (P.continuous.comp hs).const_smul t⁻¹
  have hx : ∀ᶠ z in 𝓝 (g y), z ∈ S ↔ h z = 0 := by
    have hy' : R (g y) ∈ ball 0 1 := by rwa [hr]
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (hg y hy).2,
      hR.continuousAt.eventually (isOpen_ball.eventually_mem hy')] with z hS hRz
    constructor
    · intro hmem
      obtain ⟨w,_,rfl⟩ := hS hmem
      exact hz w
    intro hzero
    have heq : g (R z) = z := by
      unfold g
      rw [smul_add,smul_smul,← sub_eq_zero.mp hzero]
      change q + (t • i (t⁻¹ • P (z - q)) + ⟪e,z - q⟫ • e) = z
      rw [map_smul,smul_inv_smul₀ ht.ne',white_projection_split he hi,sub_add_cancel,
        add_sub_cancel]
    exact heq ▸ (hg _ hRz).1
  exact ⟨hr y,hx⟩

theorem tube_wall_curvature {S : Set E3} {e q : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {t : ℝ} {v : Plane → ℝ} (hs : embedded_surface S) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (ht : 0 < t) :
    let g := fun y => q + t • (i y + v y • e)
    (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 v y) →
    (∀ y ∈ ball 0 1, g y ∈ S ∧ g '' ball 0 1 ∈ 𝓝[S] (g y)) →
    ∀ y ∈ ball 0 1, gapBaseCurvature S (g y) ≤ 2 * ‖D (D v) y‖ / t := by
  intro g hv hg y hy
  let R := fun z => t⁻¹ • i.toContinuousLinearMap.adjoint (z - q)
  let h := fun z => ⟪e,z - q⟫ - t * v (R z)
  obtain ⟨hr,hx⟩ := tube_wall_zero_set (q := q) (v := v) he hi ht hg y hy
  change R (g y) = y at hr
  obtain ⟨hc,hu,hd⟩ := tube_wall_curvature_jet (q := q) (x := g y) (v := v) he hi ht
    (by change ContDiffAt ℝ 2 v (R (g y)); rw [hr]; exact hv y hy)
  change ‖D (gradient h) (g y)‖ ≤ ‖D (D v) (R (g y))‖ / t at hd
  rw [hr] at hd
  refine (tube_wall_curvature_bound hs (hg y hy).1 hc hu hx).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hd zero_le_two

end RemovableSingularityLean.OneSidedCurvature
