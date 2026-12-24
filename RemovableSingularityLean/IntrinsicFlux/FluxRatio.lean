/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxWronskian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two-sided comparison for the logarithmic Jacobi derivative

§5. Use the full segment for the lower bound,
but only the last s/4 for the upper bound. This includes the transition
annulus of the core cutoff, where t ≥ s/3.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

theorem flux_ratio {T H s : ℝ} {K j m : ℝ → ℝ}
    (hj : j 0 = 0) (hm : m 0 = 1)
    (hj' : ∀ t ∈ Icc 0 T, HasDerivAt j (m t) t)
    (hm' : ∀ t ∈ Icc 0 T, HasDerivAt m (-K t * j t) t)
    (hH : 0 ≤ H) (hK : ∀ t ∈ Icc 0 T, K t ≤ H) (hsmall : H * T^2 ≤ 1 / 8)
    (hs : 0 < s) (ht : s/4 ≤ T) (ht' : T ≤ s)
    (hlast : ∀ t ∈ Icc (T - s/4) T, -(8 / s^2) ≤ K t) :
    0 < j T ∧ 0 < m T / j T ∧ m T / j T ≤ 6 / s ∧
      -(H*s) ≤ m T / j T - 1 / s := by
  have ht0 : 0 < T := by linarith only [hs,ht]
  have hT : T ∈ Icc 0 T := right_mem_Icc.mpr ht0.le
  have hp := mass_jacobi_lower hj hm hj' hm' hH hK hsmall
  have hjp := (half_pos ht0).trans_le (hp T hT)
  have hjn (t) (h : t ∈ Icc 0 T) : 0 ≤ j t := (div_nonneg h.1 zero_le_two).trans (hp t h)
  have hmp (t) (h : t ∈ Icc 0 T) : 0 < m t :=
    polar_jacobi_deriv_pos hj hm hj' hm' hH hK h (by
      linarith only [hsmall,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 2) hH])
  have hi : Icc (T - s/4) T ⊆ Icc 0 T := Icc_subset_Icc_left (sub_nonneg.mpr ht)
  refine ⟨hjp,div_pos (hmp T hT) hjp,?_,?_⟩
  · have hb := flux_w_upper (sub_le_self T (by positivity : 0 ≤ s/4))
      (show 0 ≤ 8 / s^2 by positivity)
      (fun t h => hj' t (hi h)) (fun t h => hm' t (hi h))
      (fun t h => hjn t (hi h)) (fun t h => (hmp t (hi h)).le) hlast
    have he : 8 / s^2 * (T - (T - s/4))^2 = 1 / 2 := by
      rw [sub_sub_cancel]
      field_simp
      ring
    rw [he] at hb
    exact (div_le_div_iff₀ hjp hs).mpr (by linarith only [hb])
  · have hb := flux_w_lower ht0.le hH hj' hm' hjn (fun t h => (hmp t h).le) hK hj
    have hlow : 1 / T - H*T ≤ m T / j T := by
      field_simp
      linarith only [hb]
    linarith only [hlow,one_div_le_one_div_of_le ht0 ht',mul_le_mul_of_nonneg_left ht' hH]

end RemovableSingularityLean.IntrinsicFlux
