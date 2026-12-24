/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Oriented tangent at a tie

§5. Rotating the difference of the incoming directions
gives the tangent to the tie. The normalization converts angular
speed in the polar fan to velocity along the interface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

/-- The oriented interface tangent per unit of angular speed. -/
@[expose] noncomputable def fluxTieTangent (n b c : E3) : E3 :=
  (2 / ‖b - c‖^2) • tubeCross n (b - c)

theorem flux_tie_reverse (n b c : E3) :
    fluxTieTangent n c b = -fluxTieTangent n b c := by
  unfold fluxTieTangent
  rw [norm_sub_rev, ← tubeCrossL_apply, ← neg_sub b c, map_neg, smul_neg, tubeCrossL_apply]

private theorem flux_tie_gap {b c : E3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hne : b ≠ c) :
    0 < 1 - ⟪c,b⟫ ∧ ‖b - c‖^2 = 2 * (1 - ⟪c,b⟫) := by
  have he : ‖b - c‖^2 = 2 * (1 - ⟪c,b⟫) := by
    rw [norm_sub_sq_real, hb, hc, real_inner_comm]
    ring
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact ⟨by linarith only [hp,he],he⟩

theorem flux_tie_norm {n b c : E3}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hnb : ⟪n,b⟫ = 0) (hnc : ⟪n,c⟫ = 0) (hne : b ≠ c) :
    ⟪n,fluxTieTangent n b c⟫ = 0 ∧ ‖fluxTieTangent n b c‖ = 2 / ‖b - c‖ := by
  obtain ⟨hp,he⟩ := flux_tie_gap hb hc hne
  have hd : 0 < ‖b - c‖^2 := (mul_pos zero_lt_two hp).trans_eq he.symm
  have hv : ‖tubeCross n (b - c)‖ = ‖b - c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [tubeCross_norm_sq, hn, inner_sub_right, hnb, hnc]
    ring
  unfold fluxTieTangent
  constructor
  · have h (w : E3) : ⟪n,tubeCross n w⟫ = 0 := by
      rw [real_inner_comm]
      simp [EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
    rw [real_inner_smul_right, h, mul_zero]
  rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_two hd)]
  have h := sq_pos_iff.mp hd
  field_simp

theorem flux_tie_tangent {n b c y : E3} {t ε j : ℝ}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hnb : ⟪n,b⟫ = 0) (hnc : ⟪n,c⟫ = 0) (hne : b ≠ c)
    (hε : ε = 1 ∨ ε = -1) (hy : y = t • b + (ε*j) • tubeCross n b) (hd : ⟪c,y⟫ = t) :
    ε • y = j • fluxTieTangent n b c := by
  let v := tubeCross n b
  let u := ⟪c,v⟫
  let k := 1 - ⟪c,b⟫
  obtain ⟨hk,he⟩ := flux_tie_gap hb hc hne
  have hscale : 2 / ‖b - c‖^2 * k = 1 := by
    rw [he]
    unfold k
    field_simp
  obtain ⟨hor,htan⟩ := flux_oriented_frame hn hb hnb
  have hex := jo_tangent_expansion hn hor htan hnc
  rw [Fin.sum_univ_two] at hex
  change ⟪c,b⟫ • b + u • v = c at hex
  have hrot : tubeCross n (b - c) = u • b + k • v := by
    have hv : tubeCrossL n v = -b := by
      change tubeCross n (tubeCross n b) = -b
      rw [tubeCross_cross, hnb, real_inner_self_eq_norm_sq, hn, one_pow, one_smul,
        zero_smul, zero_sub]
    have h₀ : tubeCrossL n b = v := rfl
    have h := congrArg (tubeCrossL n) hex
    rw [map_add, map_smul, map_smul, h₀, hv, smul_neg, ← sub_eq_add_neg] at h
    change tubeCrossL n (b - c) = u • b + (1 - ⟪c,b⟫) • v
    rw [map_sub, ← h, h₀, sub_smul, one_smul, sub_sub_eq_add_sub, add_comm v, add_sub_assoc]
  have hε₂ : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have htk : t * k = ε * j * u := by
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hd
    unfold k u v
    linarith only [hd]
  have ht : ε * t = j * (2 / ‖b - c‖^2) * u := by
    apply mul_right_cancel₀ hk.ne'
    change ε * t * k = j * (2 / ‖b - c‖^2) * u * k
    rw [mul_assoc ε t, htk, ← mul_assoc ε _ u, ← mul_assoc ε ε, hε₂, one_mul,
      mul_right_comm (j * _) u k, mul_assoc j _ k, hscale, mul_one]
  rw [hy, smul_add, smul_smul, smul_smul, ← mul_assoc ε ε, hε₂, one_mul,
    fluxTieTangent, hrot, smul_smul, smul_add, smul_smul, smul_smul, ht, mul_assoc j _ k,
    hscale, mul_one]

end RemovableSingularityLean.IntrinsicFlux
