/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStarBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finiteness of the moving curvature energy

§5. The elementary bound by the inverse radius
suffices for finiteness. It still costs the full weighted norm of
f/s and gives no comparison with the ordinary energy alone.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))
local notation "μ" => surfaceMeasure E3

theorem flux_star_energy_finite {S V K₀ P : Set E3} {H d k u : ℝ}
    {A : E3 → Q → E3 × E3} {T₀ : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hsel : FluxTurnSelection S V K₀ H d k P A T₀)
    (hu : u ∈ Ioc (0:ℝ) (1/4)) {f : E3 → ℝ} (htest : LocallyLipschitzOn S f)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
    let W₁ := ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ
    W₁ ≤ W₀ + E 64 * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ∧ W₁ < ⊤ := by
  intro s W₀ W₁
  have hc := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hc
  obtain ⟨_,_,_,_,_,_,hsub,hmeas,hfin,_,_,_,_,_,_,hw,_⟩ := ht htest hm
  suffices h : W₁ ≤ W₀ + E 64 * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) from
    ⟨h,h.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw⟩)⟩
  unfold W₀ W₁
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left' hmeas]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
  unfold fluxStarEnergy fluxEnergy
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hn : f x = 0
  · simp [hn]
  have hxv := hsub (subset_closure (show x ∈ {y ∈ S | f y ≠ 0} from ⟨hx,hn⟩))
  have hp : 0 < s x := ((flux_turn_curvature hs hsel).2.1 x hxv).1
  obtain ⟨ha,hb⟩ := flux_star_bounds hs hsel hu hxv
  have hsq := pow_le_pow_left₀ ha ((le_div_iff₀' hp).mpr hb) 2
  have he : (8 / s x)^2 * f x ^ 2 = 64 * (f x / s x)^2 := by ring
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg (f x))) _).trans
    (by rw [he]; exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
end RemovableSingularityLean.IntrinsicFlux
