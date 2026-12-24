/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One threshold for displacement, mass loss and truncation

§6. On the retained region the exponential in the
crossing bound also dominates the reciprocal cutoff radius.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Filter
open scoped Topology

theorem band_later_small {d d' A B ϑ ε : ℝ} (hd : 0 < d) (hd' : 0 < d')
    (hstep : d'/d ≤ min (1/4) ((1/1000+1/20)*ϑ/12))
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop,
      let L := d'*M
      let p := 2*exp 1*bandIntermediate (d*M)
      0 < p ∧ p ≤ 1/2 ∧ p ≤ bandLength L ∧ 6*A*p ≤ bandLength L/4 ∧
      ∀ a r θ : ℝ, 0 < a → 0 < r → bandCutoff L*r ≤ 16384*a → 0 < θ → θ ≤ 1 →
        4*(A*p*r) ≤ a/16384 ∧
        θ * (16*(B+1)*(A*p*r)/a/θ + 4*(6*A*p)*exp (3*L/ϑ)) ≤ ε := by
  obtain ⟨_,_,h⟩ := band_scale_limits (c := 0) hd hϑ
    (by norm_num : (1:ℝ)/2 < 1) (by norm_num) hstep
  let q := fun M => A*(2*exp 1*bandIntermediate (d*M))*exp (3*(d'*M)/ϑ)
  have hq : Tendsto q atTop (𝓝 0) := by
    have H := h.const_mul (A*(2*exp 1))
    rw [mul_zero] at H
    exact H.congr fun M => by unfold q;ring
  have he := hq.const_mul (16*(B+1)*16384 + 24)
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (0:ℝ),
    hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/(4*16384^2))),
    he.eventually (gt_mem_nhds hε)] with M hM hq' he'
  intro L p
  have hL : 0 ≤ L := mul_nonneg hd'.le hM
  have hp : 0 < p := by unfold p; rw [band_intermediate];positivity
  have ha' := zero_lt_one.trans_le hA
  have h₀ : A*p ≤ q M * bandLength L := by
    change A*p ≤ A*p*exp (3*L/ϑ)*exp (-(1/20)*L)
    rw [mul_assoc,← exp_add]
    refine le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr ?_)
    rw [div_add' _ _ _ hϑ.ne',le_div_iff₀ hϑ]
    linarith only [hL,mul_le_mul_of_nonneg_left hϑ' hL]
  have hq₀ : q M ≤ 1/(4*16384^2) := hq'.le
  have ht : 0 < bandLength L := exp_pos _
  have ht' : bandLength L ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) hL)
  have h₁ := mul_le_mul_of_nonneg_right hq₀ ht.le
  have hp' := mul_le_mul_of_nonneg_right hA hp.le
  refine ⟨hp,by linarith only [hp',h₀,h₁,ht',ht],
    by linarith only [hp',h₀,h₁,ht],by linarith only [h₀,h₁,ht],?_⟩
  intro a r θ ha hr hcut hθ hθ'
  have hc : bandLength L ≤ bandCutoff L := by
    rw [bandLength,bandCutoff,exp_le_exp]
    linarith only [hL]
  have hqpos : 0 ≤ q M := by unfold q;rw [band_intermediate];positivity
  have h₂ : A*p*r ≤ q M*(16384*a) := by
    refine (mul_le_mul_of_nonneg_right h₀ hr.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc hr.le).trans hcut) hqpos
  refine ⟨by linarith only [h₂,mul_le_mul_of_nonneg_right hq₀ ha.le],?_⟩
  have h₃ : 16*(B+1)*(A*p*r)/a ≤ 16*(B+1)*16384*q M := by
    rw [div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 16*(B+1))]
  rw [mul_add,mul_div_cancel₀ _ hθ.ne']
  have h₄ : 4*(6*A*p)*exp (3*L/ϑ) = 24*q M := by unfold q p L;ring
  rw [h₄]
  have h₅ : (16*(B+1)*16384 + 24)*q M ≤ ε := he'.le
  linarith only [h₃,h₅,mul_le_mul_of_nonneg_right hθ' (by positivity : 0 ≤ 24*q M)]

end RemovableSingularityLean.Weights
