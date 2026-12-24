/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign of the boundary contribution

§7. The derivative of the radial cutoff points
inward, opposite to the oriented terminal flux.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_moment_kernel_sign {n e G : E3} {ε j k t : ℝ} (Y : E3)
    (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (ho : ⟪n,e⟫ = 0)
    (hG : ⟪n,G⟫ = 0) (hε : ε = 1 ∨ ε = -1)
    (h₁ : ⟪G,e⟫ = -k) (h₂ : ⟪G,(ε*j) • tubeCross n e⟫ = k*t) :
    ⟪Y,G⟫ * j = -ε*k*⟪tubeCross n Y,t • e + (ε*j) • tubeCross n e⟫ := by
  let v := tubeCross n e
  have hv : ⟪v,v⟫ = 1 := by
    unfold v
    rw [real_inner_self_eq_norm_sq,tubeCross_norm_sq,hn,he,ho]
    norm_num
  have hvn : ⟪v,n⟫ = 0 := by
    simp [v,EuclideanSpace.inner_eq_star_dotProduct,tubeCross]
  have hw : tubeCross n v = -e := by
    unfold v
    rw [tubeCross_cross,ho,real_inner_self_eq_norm_sq,hn,one_pow,zero_smul,one_smul,zero_sub]
  have hy : ⟪tubeCross n Y,e⟫ = -⟪Y,v⟫ := by
    have h := tube_cross_pair n v n Y
    rw [hw,inner_neg_right,real_inner_self_eq_norm_sq,hn,one_pow,hvn,mul_zero,
      one_mul,sub_zero,real_inner_comm Y v] at h
    linarith only [h]
  have hy' : ⟪tubeCross n Y,v⟫ = ⟪Y,e⟫ := by
    unfold v
    rw [tube_cross_pair,real_inner_self_eq_norm_sq,hn,one_pow,real_inner_comm n e,ho,
      mul_zero,one_mul,sub_zero,real_inner_comm Y e]
  have hg : G = ⟪v,G⟫ • v + ⟪G,e⟫ • e := by
    have h := tube_cross_identity n e n e G
    change ⟪v,v⟫ • G - ⟪v,G⟫ • v =
      (⟪n,G⟫ * ⟪e,e⟫ - ⟪n,e⟫ * ⟪e,G⟫) • n +
      (⟪n,n⟫ * ⟪e,G⟫ - ⟪n,G⟫ * ⟪e,n⟫) • e at h
    rw [hv,hG,ho,real_inner_self_eq_norm_sq n,hn,one_pow,zero_mul,zero_mul,sub_zero,
      zero_smul,one_mul,zero_mul,sub_zero,zero_add,one_smul,real_inner_comm G e] at h
    exact (sub_eq_iff_eq_add'.mp h)
  have heq : ⟪Y,G⟫ = ⟪v,G⟫ * ⟪Y,v⟫ + ⟪G,e⟫ * ⟪Y,e⟫ := by
    exact (congrArg (fun z => ⟪Y,z⟫) hg).trans (by rw [inner_add_right,
      real_inner_smul_right,real_inner_smul_right])
  change ⟪G,(ε*j) • v⟫ = k*t at h₂
  rw [real_inner_smul_right,real_inner_comm v G] at h₂
  change ⟪Y,G⟫ * j = -ε*k*⟪tubeCross n Y,t • e + (ε*j) • v⟫
  rw [heq,h₁,inner_add_right,real_inner_smul_right,real_inner_smul_right,hy,hy']
  rcases hε with h|h <;> rw [h] at h₂ ⊢ <;>
    linarith only [congrArg (fun a => a * ⟪Y,v⟫) h₂]

end RemovableSingularityLean.Weights
