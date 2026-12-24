/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxExteriorRays
import RemovableSingularityLean.IntrinsicFlux.FluxRayBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated cost of the exterior radial error

§5. Use the ordinary energy and
the second divergence moment on the same exterior. A coefficient
of three suffices after squaring the pointwise estimate.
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
local notation "D" => fderiv ℝ

local notation "μ" => surfaceMeasure E3

private theorem flux_radius_square {a b u f C s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (h : r ≤ C * (1 + a + |u|)) :
    f^2 * r^2 ≤ 3*C^2 * ((b^2 + (1+a^2)*f^2) + f^2 * (|u| / s + u^2)) := by
  have he : (1 + a + |u|)^2 ≤ 3 * (1 + a^2 + u^2) := by
    nlinarith only [sq_nonneg (1-a),sq_nonneg (1-|u|),sq_nonneg (a-|u|),sq_abs u]
  calc
    _ ≤ f^2 * (C * (1 + a + |u|))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr h _) (sq_nonneg f)
    _ = C^2 * f^2 * (1 + a + |u|)^2 := by ring
    _ ≤ C^2 * f^2 * (3 * (1 + a^2 + u^2)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 3*C^2 * ((1+a^2)*f^2 + f^2 * u^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left (sq_nonneg b))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg f)))
      (by positivity)

theorem flux_exterior_energy {S V K P : Set E3} {H d k C : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (htest : LocallyLipschitzOn S f)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    {R : E3 → E3} (hr : ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Ioc (-π) π,
      ∀ t ∈ Ioo (k * cappedRadius S d p / 20) (T p θ), let x := (A p (t,θ)).1
      ‖R x‖ ≤ C * (1 + gapBaseCurvature S x + |fluxError S (fluxRadius S P d k) x|)) :
    let Ω := fluxOmega S P d k
    let W := ∫⁻ y in S, fluxEnergy S f y ∂μ
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    (∫⁻ y in Ω, E (f y ^ 2 * ‖R y‖ ^ 2) ∂μ) ≤ E (3*C^2) * (1 + D₀) * W := by
  intro Ω W D₀
  let s := fluxRadius S P d k
  have hae := flux_exterior_rays hs hd hk hsel
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hPK := hsel.2.1
  have hcopy := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,hmm,_,_,_,_,hb,_⟩ := ht htest hm
  have hi : (∫⁻ y in Ω, fluxEnergy S f y ∂μ) ≤ W :=
    lintegral_mono_set (show Ω ⊆ S from fun _ h => h.1)
  rw [mul_assoc,add_mul,one_mul]
  refine le_trans ?_ (mul_le_mul_right (add_le_add hi hb) _)
  rw [← lintegral_add_right' _ hmm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hΩ,hae] with x hx h
  by_cases hn : f x = 0
  · simp [hn]
  obtain ⟨p,hp,θ,hθ,t,ht,rfl⟩ := h (hm x hx.1 hn)
  have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num : (0:ℝ) < 20)
  have hp₀ : 0 < s (A p (t,θ)).1 := by
    rw [show s (A p (t,θ)).1 = _ from
      (flux_ray_branch hs hd hk hcopy hp hθ ⟨hl.trans ht.1,ht.2⟩).2.2.1]
    exact add_pos hl (hl.trans ht.1)
  unfold fluxEnergy fluxMoments
  refine (ENNReal.ofReal_le_ofReal (flux_radius_square (b := ‖gapBaseGradient S f (A p (t,θ)).1‖)
    (f := f (A p (t,θ)).1) hp₀ (norm_nonneg _) (hr p hp θ hθ t ht))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right ENNReal.ofReal_add_le _
end RemovableSingularityLean.IntrinsicFlux
