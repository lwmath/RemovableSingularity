/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCoreCurvature
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Control on the inner circles

§5. At the core radius the radius function is
twice the elapsed time. Multiplying the curvature by that radius
allows direct comparison with the circle estimate on the same fans.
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

private theorem flux_core_scalar {M k a s : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (ha : s*a ≤ k/5)
    (u : ℝ) (v : E3) :
    u^2 * (M * (a * ‖v‖)) ≤ (M * (k/5)) * (u^2 * (‖v‖ / s)) := by
  calc
    _ = (M * (s*a)) * (u^2 * (‖v‖ / s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hM) (by positivity)

theorem flux_core_sum {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (f : E3 → ℝ) {B : Data → Cov}
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀ p ∈ fluxFrames, ‖B p‖ ≤ M) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let γ := fun p θ => (A p (l p,θ)).1
    let s := fluxRadius S P d k
    ∀ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) →
    let b := fun p : Z => fluxBoundaryValue (A p) ν B f (fun _ => l p)
    E |∑' p : Z, ε p * ∫ θ in -π..π, b p θ| ≤
      E (M * (k/5)) * ∑' p : Z, fluxCircleTrace s f (γ p) := by
  intro Z l γ s ε hε b
  rw [← Real.eNorm_eq_ofReal_abs,← ENNReal.tsum_mul_left]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
  have h1 : |ε p| = 1 := by rcases hε p with hp | hp <;> simp [hp]
  have hπ := (neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos
  rw [Real.eNorm_eq_ofReal_abs,abs_mul,h1,one_mul,← Real.eNorm_eq_ofReal_abs,
    intervalIntegral.integral_of_le hπ.le,fluxCircleTrace,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hv := flux_core_value hs hproper ho hd hd' hk hK hsel p.property hν f hM θ hθ
  obtain ⟨hs',ha⟩ := flux_core_curvature hs hd hk hsel p.property θ hθ
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_mul (show 0 ≤ M * (k/5) by positivity)]
  exact ENNReal.ofReal_le_ofReal (hv.trans (flux_core_scalar hm hs' ha _ _))


end RemovableSingularityLean.IntrinsicFlux
