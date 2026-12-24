/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxRiccati
import Mathlib.Tactic.Linarith

/-!
# Control of the corrected Jacobi defect

§5. Take the curvature ceiling itself as the coefficient
of the linear correction. Its product with s² is bounded by two even
on the inner transition annulus.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

/-- The nonnegative correction used for absorption. -/
@[expose] noncomputable def fluxCorrected (j m : ℝ → ℝ) (l H t : ℝ) : ℝ :=
  fluxDefect j m l t + H * (l + t)

theorem flux_corrected_bounds {T H l : ℝ} {K j m : ℝ → ℝ}
    (hj : j 0 = 0) (hm : m 0 = 1)
    (hj' : ∀ t ∈ Icc 0 T, HasDerivAt j (m t) t)
    (hm' : ∀ t ∈ Icc 0 T, HasDerivAt m (-K t * j t) t)
    (hH : 0 ≤ H) (hK : ∀ t ∈ Icc 0 T, K t ≤ H) (hsmall : H * T^2 ≤ 1 / 8)
    (hl : 0 < l) (ht : l ≤ 3*T)
    (hlast : ∀ t ∈ Icc (T - (l+T)/4) T, -(8 / (l+T)^2) ≤ K t) :
    let s := l + T
    let U := fluxCorrected j m l H
    0 < j T ∧ 0 < m T / j T ∧ m T / j T ≤ 6 / s ∧
      |fluxDefect j m l T| ≤ 6 / s ∧ 0 ≤ U T ∧ U T ≤ 8 / s ∧
      |H * (2 + s * (m T / j T))| ≤ 8*H ∧
      HasDerivAt (fun t => j t * U t)
        (j T * (-K T - U T / s + H * (2 + s * (m T / j T)))) T := by
  intro s U
  have ht0 : 0 < T := by linarith only [ht,hl]
  have hs : 0 < s := add_pos hl ht0
  have hT : T ∈ Icc 0 T := right_mem_Icc.mpr ht0.le
  obtain ⟨hp,hmn,hmx,hlow⟩ := flux_ratio hj hm hj' hm' hH hK hsmall hs
    (by unfold s; linarith only [ht]) (le_add_of_nonneg_left hl.le) hlast
  have hpos : 0 ≤ U T := by
    change 0 ≤ m T / j T - 1 / s + H*s
    linarith only [hlow]
  have hf : |fluxDefect j m l T| ≤ 6 / s := by
    change |m T / j T - 1 / s| ≤ 6 / s
    apply abs_le.mpr
    constructor
    · linarith only [hmn,div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 6) hs.le]
    · exact (sub_le_self _ (by positivity)).trans hmx
  have hh : H * s^2 ≤ 2 := by
    have hu : s ≤ 4*T := by unfold s; linarith only [ht]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hu 2) hH,hsmall]
  have hub : U T ≤ 8 / s := by
    have hhs : H * s ≤ 2 / s := (le_div_iff₀ hs).mpr (by linarith only [hh])
    change fluxDefect j m l T + H*s ≤ 8 / s
    exact (add_le_add (abs_le.mp hf).2 hhs).trans_eq (by rw [← add_div]; norm_num)
  refine ⟨hp,hmn,hmx,hf,hpos,hub,?_,(flux_riccati hs (hj' T hT) (hm' T hT) hp).2.2 H⟩
  have he := flux_riccati_error (l := l) (t := T) hs
    ((abs_of_pos hmn).trans_le hmx) H
  rw [abs_of_nonneg hH] at he
  exact he.trans_eq (by ring)

end RemovableSingularityLean.IntrinsicFlux
