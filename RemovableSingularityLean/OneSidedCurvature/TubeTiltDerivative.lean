/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffAlign
import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivatives of the components of the projected normal

§4. Subtract the projected shape difference before estimating
the differential of the tilt vector. Each of the three remaining
terms contains the difference of the aligned unit normals. The sign
is selected after differentiation, including at a perpendicular tie.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

/-- Differentiate the projected normal along an arbitrary surface tangent. -/
theorem tube_tilt_diff {m N : E3 → E3} {x z : E3}
    (hm : DifferentiableAt ℝ m x) (hN : DifferentiableAt ℝ N x) (hz : ⟪m x,z⟫ = 0) :
    let v := fun y => svProj (N y) (m y)
    let A := (D m x).comp (svProj (m x))
    D v x z = svProj (N x) (A z) -
      (⟪D N x z,m x⟫ • N x + ⟪N x,m x⟫ • D N x z) := by
  intro v A
  have ha : A z = D m x z := by
    change D m x (z - ⟪m x,z⟫ • m x) = _
    rw [hz,zero_smul,sub_zero]
  have hi := hN.inner ℝ hm
  have hp : DifferentiableAt ℝ (fun y => ⟪N y,m y⟫ • N y) x := hi.smul hN
  rw [ha]
  change D (fun y => m y - ⟪N y,m y⟫ • N y) x z =
    (D m x z - ⟪N x,D m x z⟫ • N x) - _
  rw [fderiv_fun_sub hm hp,fderiv_fun_smul hi hN,sub_apply,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,fderiv_inner_apply ℝ hN hm,add_smul]
  abel

/-- The error when the shape operator is compared to the projected reference derivative. -/
theorem tube_tilt_error {n N z : E3} {A H : E3 →L[ℝ] E3} {M d f : ℝ}
    (hN : ‖N‖ = 1) (hz : ⟪n,z⟫ = 0) (hH : ‖H‖ ≤ M) (ho : ∀ u, ⟪N,H u⟫ = 0)
    (hc : ‖n - N‖ ≤ 2 * f) (hd : ‖A - H.comp (svProj N)‖ ≤ d) :
    ‖svProj N (A z) - (⟪H z,n⟫ • N + ⟪N,n⟫ • H z)‖ ≤ (d + 6 * M * f) * ‖z‖ := by
  let R := H.comp (svProj N)
  have hr : svProj N (R z) = R z := by
    change R z - ⟪N,H (svProj N z)⟫ • N = R z
    rw [ho,zero_smul,sub_zero]
  have hr' : R z = H z - ⟪N,z⟫ • H N := by
    change H (z - ⟪N,z⟫ • N) = _
    rw [map_sub,map_smul]
  have he : svProj N (A z) - (⟪H z,n⟫ • N + ⟪N,n⟫ • H z) =
      svProj N ((A - R) z) + (⟪N,N - n⟫ • H z - ⟪N - n,z⟫ • H N - ⟪H z,n - N⟫ • N) := by
    have hperp : ⟪H z,N⟫ = 0 := (real_inner_comm _ _).trans (ho z)
    rw [sub_apply,map_sub,hr,hr',inner_sub_right,inner_sub_left,inner_sub_right,
      real_inner_self_eq_norm_sq,hN,one_pow,hz,hperp,sub_zero,sub_zero,sub_smul,one_smul]
    abel
  have hm := (norm_nonneg _).trans hH
  have hf : 0 ≤ f := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hc) zero_lt_two
  have h₀ : ‖svProj N ((A - R) z)‖ ≤ d * ‖z‖ :=
    (tube_proj_le hN _).trans ((A - R).le_of_opNorm_le hd z)
  have hc' : ‖N - n‖ ≤ 2 * f := (norm_sub_rev _ _).trans_le hc
  have h₁ : ‖⟪N,N - n⟫ • H z‖ ≤ 2 * f * (M * ‖z‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    have h := abs_real_inner_le_norm N (N - n)
    rw [hN,one_mul] at h
    exact mul_le_mul (h.trans hc') (H.le_of_opNorm_le hH z) (norm_nonneg _) (by positivity)
  have h₂ : ‖⟪N - n,z⟫ • H N‖ ≤ 2 * f * ‖z‖ * M := by
    rw [norm_smul,Real.norm_eq_abs]
    have h := H.le_of_opNorm_le hH N
    rw [hN,mul_one] at h
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))) h (norm_nonneg _) (by positivity)
  have h₃ : ‖⟪H z,n - N⟫ • N‖ ≤ M * ‖z‖ * (2 * f) := by
    rw [norm_smul,Real.norm_eq_abs,hN,mul_one]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (H.le_of_opNorm_le hH z) hc (norm_nonneg _) (by positivity))
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h₀ ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃))).trans_eq ?_)
  ring

private theorem tube_tilt_adjoint {n t : E3} {L : E3 →L[ℝ] E3} {K : ℝ}
    (hn : ‖n‖ = 1) (ht : ‖t‖ = 1) (hk : 0 ≤ K)
    (hb : ∀ z, ⟪n,z⟫ = 0 → ‖L z‖ ≤ K * ‖z‖) :
    ‖svProj n (L.adjoint t)‖ ≤ K := by
  let G := svProj n (L.adjoint t)
  have hg : ⟪n,G⟫ = 0 := tube_proj_tangent hn _
  have hp : svProj n G = G := by
    change G - ⟪n,G⟫ • n = G
    rw [hg,zero_smul,sub_zero]
  have he : ‖G‖ * ‖G‖ = ⟪t,L G⟫ := by
    rw [← sq,← real_inner_self_eq_norm_sq]
    change ⟪svProj n (L.adjoint t),G⟫ = _
    rw [tube_proj_inner,hp,ContinuousLinearMap.adjoint_inner_left]
  rcases (norm_nonneg G).eq_or_lt with h|h
  · exact h.symm.trans_le hk
  apply le_of_mul_le_mul_right _ h
  exact he.trans_le ((real_inner_le_norm t _).trans (by rw [ht,one_mul]; exact hb G hg))

/-- Every fixed unit component of the projected normal has a tangential
gradient bounded by the shape defect plus the reference tilt error.
No lower bound on the tilt is needed. -/
theorem tube_tilt_derivative {S U : Set E3} {x e t : E3} {g w : E3 → ℝ} {M : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (ho : IsOpen U) (he : ‖e‖ = 1)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hl : ∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1)
    (hm : ∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M)
    (hxU : x ∈ U) (ht : ‖t‖ = 1) :
    let N := leafNormal (graphHeight e w)
    let v := fun y => svProj (N y) (leafNormal g y)
    ‖gapBaseGradient S (fun y => ⟪t,v y⟫) x‖ ≤
      tubeDefect S N (tubeReference e w) x + 6 * M * tubeTilt S e w x := by
  intro N v
  let h := graphHeight e w
  let m := leafNormal g
  let A := (D m x).comp (svProj (m x))
  let H := D N x
  let d := tubeDefect S N (tubeReference e w) x
  let f := tubeTilt S e w x
  have hw' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e) :=
    (ho.eventually_mem hxU).mono hw
  obtain ⟨hrep,_,_,hcomp⟩ := tube_angular_gradient hs hx hg he hw'
  obtain ⟨hc,hr,hD,_⟩ := tube_height_jet he hw hl hm hxU
  have hp : gradient h x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr.1)
  have hN : ‖N x‖ = 1 := NormedSpace.norm_normalize hp
  obtain ⟨hd,_,hformula⟩ := tube_shape_formula hc hp
  have hH : ‖H‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD) fun z => ?_
    calc
      ‖H z‖ ≤ ‖gradient h x‖ * ‖H z‖ := le_mul_of_one_le_left (norm_nonneg _) hr.1
      _ = ‖svProj (N x) (D (gradient h) x z)‖ := by
        rw [← hformula,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := (tube_proj_le hN _).trans ((D (gradient h) x).le_of_opNorm_le hD z)
  have hperp (z) : ⟪N x,H z⟫ = 0 := by
    have hu := tube_proj_tangent hN (D (gradient h) x z)
    rw [← hformula,real_inner_smul_right] at hu
    exact (mul_eq_zero.mp hu).resolve_left (norm_ne_zero_iff.mpr hp)
  have halign := tube_aff_align hs hx hg he (hc.differentiableAt (by decide))
  have hd₀ : 0 ≤ d := halign.elim (fun h => (norm_nonneg _).trans h.2.2)
    (fun h => (norm_nonneg _).trans h.2.2)
  have hf : 0 ≤ f := (norm_nonneg (v x)).trans_eq (hrep.self_of_nhdsWithin hx).symm
  have hM := (norm_nonneg _).trans hH
  obtain ⟨hmc,hmu,_,_⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hmd : DifferentiableAt ℝ m x := hmc.differentiableAt one_ne_zero
  have hmn : ‖m x‖ = 1 := hmu
  rw [hcomp t]
  refine tube_tilt_adjoint hmn ht (show 0 ≤ d + 6 * M * f by positivity) ?_
  intro z hz
  have hid : D v x z = svProj (N x) (A z) -
      (⟪H z,m x⟫ • N x + ⟪N x,m x⟫ • H z) := tube_tilt_diff hmd hd hz
  rw [hid]
  rcases halign with ⟨_,hclose,hbound⟩|⟨_,hclose,hbound⟩
  · exact tube_tilt_error (A := A) hN hz hH hperp hclose hbound
  have hz' : ⟪-m x,z⟫ = 0 := by rw [inner_neg_left,hz,neg_zero]
  have hneg := tube_tilt_error (A := -A) hN hz' hH hperp hclose hbound
  rw [neg_apply,map_neg,inner_neg_right,inner_neg_right,neg_smul,neg_smul,← neg_add,
    neg_sub_neg,norm_sub_rev] at hneg
  exact hneg

end RemovableSingularityLean.OneSidedCurvature
