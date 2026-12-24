/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
public import RemovableSingularityLean.OneSidedCurvature.MassCorePath
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Intrinsic disks in the two physical patches

§6. Center the normalized parametrization at the point above
the origin, whose height need not vanish. Continue the graph identity
along short paths using relative openness in the original surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology RemovalCriteria
open scoped ENNReal RealInnerProductSpace InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_band_core {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : tubeWallUnit T c e a i v) :
    let g := fun z => c + a • (i z + v z • e)
    ∀ x : E3, intrinsicEDist T (g 0) x < ENNReal.ofReal (a * r) →
      ∃ z ∈ ball (0:Plane) r, g z = x := by
  intro g x hx
  let G := fun z => i z + v z • e - v 0 • e
  let P := i.toContinuousLinearMap.adjoint
  have hPi (z) : P (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hPG (z) : P (G z) = z := by
    simp only [G,map_sub,map_add,map_smul,hPe,hPi,smul_zero,add_zero,sub_zero]
  have hG : G 0 = 0 := by simp [G]
  let A := fun w : E3 => g 0 + a • w
  have hAG (z) : A (G z) = g z := by
    simp only [A,g,G,map_zero,zero_add,smul_sub,add_assoc,add_sub_cancel]
  have hA : Function.Injective A := by
    intro w w' hw
    exact smul_right_injective _ ha.ne' (add_left_cancel hw)
  have hc : ContinuousOn G (ball 0 r) := by
    intro y hy
    have hu := (hv.1 y (ball_subset_ball hr' hy)).continuousAt
    exact ((i.continuous.continuousAt.add (hu.smul continuousAt_const)).sub
      continuousAt_const).continuousWithinAt
  have hinv (y) (hy : y ∈ ball 0 r) :
      ∀ᶠ z in 𝓝 (G y), g 0 + (a⁻¹)⁻¹ • z ∈ T → G (P z) = z := by
    have hm : ∀ᶠ z in 𝓝[T] (g y), z ∈ g '' ball 0 1 :=
      (hv.2.2 y (ball_subset_ball hr' hy)).2
    have ht : Tendsto A (𝓝 (G y)) (𝓝 (g y)) := by
      rw [← hAG y]
      have hcont : Continuous A := continuous_const.add (continuous_id.const_smul a)
      exact hcont.continuousAt
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hm)] with z hz
    rw [inv_inv]
    intro hzT
    obtain ⟨w,_,hw⟩ := hz hzT
    have hw' := hA ((hAG w).trans hw)
    rw [← hw',hPG]
  have hs : intrinsicEDist T (g 0) x < ENNReal.ofReal (r / a⁻¹) := by
    rwa [div_inv_eq_mul,mul_comm]
  let w := a⁻¹ • (x - g 0)
  have hw : G (P w) = w :=
    mass_core_path (inv_pos.mpr ha) (white_projection_lipschitz i) hG hc hinv hs
  have hd := (edist_le_intrinsicEDist T (g 0) x).trans_lt hx
  rw [edist_dist,dist_comm,dist_eq_norm,ENNReal.ofReal_lt_ofReal_iff (mul_pos ha hr)] at hd
  have hnorm : ‖w‖ < r := by
    rw [show w = a⁻¹ • (x - g 0) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
      inv_mul_lt_iff₀ ha]
    exact hd
  have hp : ‖P w‖ ≤ ‖w‖ := by simpa [P] using (white_projection_lipschitz i).dist_le_mul w 0
  refine ⟨P w,mem_ball_zero_iff.mpr (hp.trans_lt hnorm),?_⟩
  rw [← hAG,hw]
  simp [A,w,smul_inv_smul₀ ha.ne']

end RemovableSingularityLean.OneSidedCurvature
