/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnEndpoint
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the three endpoint errors

§7. Use the actual surface-area integral of the log
gradient on the open domain, including the zero components. The
curvature, Hölder, and log-gradient terms allow separate choices
of parameters, respectively 1, the square root of the energy
parameter, and the energy parameter divided by a fixed small number.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature Weights
open scoped Real RealInnerProductSpace

local notation "μ" => radialMeasure
local notation "ν" => surfaceMeasure E3
local notation "Cov" => E3 →L[ℝ] ℝ

variable {S k G U : Set E3} {Y N Z : E3 → E3} {f φ Δ K W : E3 → ℝ}
    {l b B H D L J α τ : ℝ}

theorem full_turn_domain_measurable (hs : embedded_surface S) :
    MeasurableSet (fullTurnDomain S Y N l b) := by
  apply measurableSet_gap_surface
  intro x hx
  obtain ⟨g,hg⟩ := hs _ hx.1
  have he : fullTurnDomain S Y N l b =ᶠ[𝓝 x] S := by
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (full_turn_domain_open hx)] with z hz
    exact ⟨fun h => h.1,hz⟩
  exact ⟨g,hg.congr he.symm⟩

/-- Move the log-gradient term from the area estimate of the
gap lemma to radial area on the good set. -/
theorem full_turn_log_integral (hG : MeasurableSet G) (hU : MeasurableSet U)
    (hsub : ∀ x ∈ G, f x ≠ 0 → x ∈ U) (hne : ∀ x ∈ G, x ≠ 0)
    (he : EqOn φ f G) (hi : IntegrableOn (fun x => φ x^2 * ‖Z x‖^2) U ν)
    (hJ : (∫ x in U, φ x^2 * ‖Z x‖^2 ∂ν) ≤ J) :
    IntegrableOn (fun x => f x^2 * (‖x‖ * ‖Z x‖)^2) G μ ∧
      (∫ x in G, f x^2 * (‖x‖ * ‖Z x‖)^2 ∂μ) ≤ J := by
  let A := fun x => f x^2 * (‖x‖ * ‖Z x‖)^2
  let R := fun x => φ x^2 * ‖Z x‖^2
  have hR : Integrable (U.indicator R) ν := (integrable_indicator_iff hU).mpr hi
  have hu : EqOn (U.indicator R) (fun x => ‖x‖ ^ (-2 : ℝ) * A x) G := by
    intro x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
      dsimp only [R,A]
      rw [he hx,Real.rpow_neg (norm_nonneg x),Real.rpow_two,mul_pow]
      have h₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hne x hx)
      rw [← mul_assoc,← mul_assoc,mul_comm (‖x‖^2)⁻¹,mul_assoc (f x^2),
        inv_mul_cancel₀ (pow_ne_zero 2 h₀),mul_one]
    rw [indicator_of_notMem h]
    simp [A,not_ne_iff.mp (mt (hsub x hx) h)]
  rw [(full_turn_radial_change hG A).1,(full_turn_radial_change hG A).2,
    ← setIntegral_congr_fun hG hu]
  refine ⟨hR.integrableOn.congr_fun hu hG,?_⟩
  refine (setIntegral_le_integral hR ?_).trans ?_
  · exact Eventually.of_forall fun x => indicator_nonneg (fun _ _ => by unfold R; positivity) _
  rwa [integral_indicator hU]

private theorem full_turn_endpoint_young {d z : ℝ} (hτ : 0 < τ) :
    d*z ≤ τ⁻¹*d^2 + τ*z^2 := by
  rw [← div_eq_inv_mul,← sub_le_iff_le_add,le_div_iff₀ hτ]
  linarith only [sq_nonneg (d-τ*z),sq_nonneg d,sq_nonneg (τ*z)]

private theorem full_turn_endpoint_half {d : ℝ} (hd : 0 ≤ d) (hα : 0 < α) :
    d*Real.sqrt d ≤ α⁻¹*d^2 + α^3 := by
  rcases le_total (Real.sqrt d) α with h | h
  · have hd' := pow_le_pow_left₀ (Real.sqrt_nonneg d) h 2
    rw [Real.sq_sqrt hd] at hd'
    have h₁ := mul_le_mul hd' h (Real.sqrt_nonneg d) (sq_nonneg α)
    linarith only [h₁,show 0 ≤ α⁻¹*d^2 by positivity]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [← div_eq_inv_mul,le_div_iff₀ hα]
  have h₁ := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg d)
  rw [Real.mul_self_sqrt hd] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ hd]

private theorem full_turn_endpoint_weight {u d c z : ℝ} {w : E3} {A : Cov}
    (hB : 0 ≤ B) (hA : ‖A‖ ≤ B) (hH : 0 ≤ H) (hα : 0 < α) (hτ : 0 < τ)
    (hb : u ≠ 0 → 0 ≤ d ∧ ‖w‖ ≤ 96*d*c + H*d*Real.sqrt d + 216*d*z) :
    |u^2 * A w| ≤ B * (96*(u^2*d^2 + u^2*c^2) +
      H*(α⁻¹*(u^2*d^2) + α^3*u^2) + 216*(τ⁻¹*(u^2*d^2) + τ*(u^2*z^2))) := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨hd,hw⟩ := hb hu
  rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
  refine (mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA w) (sq_nonneg u)).trans ?_
  have h₁ : d*c ≤ d^2+c^2 := by
    linarith only [sq_nonneg (d-c),sq_nonneg c,sq_nonneg d]
  have h₂ : ‖w‖ ≤ 96*(d^2+c^2) + H*(α⁻¹*d^2 + α^3) + 216*(τ⁻¹*d^2 + τ*z^2) := by
    linarith only [hw,h₁,mul_le_mul_of_nonneg_left (full_turn_endpoint_half hd hα) hH,
      full_turn_endpoint_young (d := d) (z := z) hτ]
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hB (sq_nonneg u))]

/-- Integration with explicit square-integrability hypotheses.
The log-gradient square is entered in radial units. -/
theorem full_turn_endpoint_integral {V : E3 → E3} {A : E3 → Cov}
    (hG : MeasurableSet G) (hB : 0 ≤ B) (hA : ∀ x ∈ G, ‖A x‖ ≤ B)
    (hH : 0 ≤ H) (hα : 0 < α) (hτ : 0 < τ)
    (hpt : ∀ x ∈ G, f x ≠ 0 → 0 ≤ Δ x ∧
      ‖V x‖ ≤ 96*Δ x*K x + H*Δ x*Real.sqrt (Δ x) + 216*Δ x*W x)
    (hi : IntegrableOn (fun x => f x^2) G μ)
    (hiD : IntegrableOn (fun x => f x^2 * Δ x^2) G μ)
    (hiK : IntegrableOn (fun x => f x^2 * K x^2) G μ)
    (hiW : IntegrableOn (fun x => f x^2 * W x^2) G μ)
    (hn : (∫ x in G, f x^2 ∂μ) ≤ 1) (hD : (∫ x in G, f x^2 * Δ x^2 ∂μ) ≤ D)
    (hL : (∫ x in G, f x^2 * K x^2 ∂μ) ≤ L) (hJ : (∫ x in G, f x^2 * W x^2 ∂μ) ≤ J) :
    |∫ x in G, f x^2 * A x (V x) ∂μ| ≤
      B * (96*(D + L) + H*(α⁻¹*D + α^3) + 216*(τ⁻¹*D + τ*J)) := by
  have h₁ := (hiD.add hiK).const_mul 96
  have h₂ := ((hiD.const_mul α⁻¹).add (hi.const_mul (α^3))).const_mul H
  have h₃ := ((hiD.const_mul τ⁻¹).add (hiW.const_mul τ)).const_mul 216
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((h₁.add h₂).add h₃).const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hG] with x hx using
      full_turn_endpoint_weight hB (hA x hx) hH hα hτ (hpt x hx)
  rw [integral_const_mul,integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,
    integral_add' hiD hiK,integral_const_mul,integral_add' (hiD.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add' (hiD.const_mul _) (hiW.const_mul _),integral_const_mul,integral_const_mul]
  have hu := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ α^3)
  rw [mul_one] at hu
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hD hL) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hD (by positivity)) hu) hH))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hD (by positivity))
      (mul_le_mul_of_nonneg_left hJ hτ.le)) (by norm_num))) hB

end RemovableSingularityLean.StableRemoval
