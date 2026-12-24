/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCutIBP
public import RemovableSingularityLean.StableRemoval.RadialCutDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform integral majorant and convergence at each point

§7. At a positive speed the cut coefficient eventually
agrees on a relative neighborhood. At a zero speed the direction
of differentiation vanishes for every regularization.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
open Real

theorem radial_cut_limit {F : E3 → E3 → ℝ} {S : Set E3} {N e : E3 → E3}
    {f : E3 → ℝ} {x : E3} (hx : x ∈ S) (hx' : x ≠ 0)
    (hc : ContinuousOn N S) (hn : ‖N x‖ = 1) (ht : ⟪N x,e x⟫ = 0)
    (hγ : radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {t : ℕ → ℝ} (ht' : ∀ i, 0 < t i) (hlim : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ i in atTop, radialCutA F N e (t i) x = radialA F N e x ∧
      radialDivergence S N e (radialCutA F N e (t i)) f x =
        radialDivergence S N e (radialA F N e) f x := by
  rcases (show 0 ≤ radialSpeed N x from Real.sqrt_nonneg _).eq_or_lt with hz|hp
  · have hdir := radial_direction hn ht hγ
    rw [← hz,zero_smul] at hdir
    refine Eventually.of_forall fun i => ?_
    have heq : radialCutA F N e (t i) x = radialA F N e x := by
      simp [radialCutA,radialA,← hz,radialFrameRoot,fluxFrameP]
    exact ⟨heq,by simp only [radialDivergence,radialTest,radialDrift,heq,hdir,inner_zero_right]⟩
  have hg : ContinuousWithinAt (radialSpeed N) S x :=
    (continuousWithinAt_const.sub
      (((continuousWithinAt_id.inner (𝕜 := ℝ) (hc x hx)).div
        continuousAt_id.norm.continuousWithinAt (norm_ne_zero_iff.mpr hx')).pow 2)).sqrt
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (sq_pos_of_pos hp)))] with i hi
  have hv : 2*t i < radialSpeed N x^2 := by
    have hh : t i < radialSpeed N x^2 / 2 := hi
    linarith only [hh]
  have h : radialCutA F N e (t i) =ᶠ[𝓝[S] x] radialA F N e := by
    filter_upwards [(hg.pow 2).eventually (lt_mem_nhds hv)] with y hy
    have hχ : smoothTransition (radialSpeed N y^2 / t i - 1) = 1 := by
      apply smoothTransition.one_of_one_le
      have hh : 2 * t i < radialSpeed N y^2 := hy
      rw [le_sub_iff_add_le,le_div_iff₀ (ht' i)]
      linarith only [hh]
    simp only [radialCutA,hχ,one_mul]
    ring
  have heq := h.self_of_nhdsWithin hx
  refine ⟨heq,?_⟩
  simp only [radialDivergence,radialTest,radialDrift,heq,gapBaseGradient,gapTangentialGradient,
    gradientWithin,h.fderivWithin_eq_of_mem hx]

private theorem radial_divergence_cost {f a j r k u d h C M : ℝ}
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hm : 0 ≤ M) (ha : |a| ≤ M)
    (hd : |d| ≤ C * (1+r*k)) (hh : |h| ≤ 1) (hj : |j| ≤ r) (ht : |u| ≤ 2*k) (z : ℝ) :
    |a*z + 2*(f^2*a*h^2) + f^2*(d-a*j*u)| ≤ M * |z| +
      (4*M+C)*(f^2*(1+r*k)) := by
  have h₀ : |a*z| ≤ M * |z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h₁ : |2*(f^2*a*h^2)| ≤ 2 * (f^2*M) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_pow,abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) hh)).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _)))
      (by norm_num)
  have h₂ : |a*j*u| ≤ M*r*(2*k) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha hj (abs_nonneg _) hm) ht (abs_nonneg _) (by positivity)
  have h₃ : |f^2*(d-a*j*u)| ≤ f^2 * (C * (1+r*k) + M*r*(2*k)) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hd h₂)) (sq_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₃).trans ?_)
  linarith only [show 0 ≤ M*f^2 by positivity,show 0 ≤ M*f^2*r*k by positivity]

theorem radial_divergence_majorant {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → ContinuousOn N S →
      (∀ y ∈ S, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0) →
      (∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y) →
      (∀ x ∈ S, f x ≠ 0 → ‖x‖ < 1/8) → ∀ x ∈ S, ∀ t : ℝ,
      |radialDivergence S N e (radialCutA F N e t) f x| ≤
        L⁻¹ * |radialTest S N (fun _ => 1) f x| +
          C * (f x^2 * (1+‖x‖*gapBaseCurvature S x)) := by
  obtain ⟨C,hC,hb⟩ := radial_cut_derivative hL hf hell
  refine ⟨4*L⁻¹+C,by positivity,?_⟩
  intro S N e f hs hp hc hn he hγ hr x hx t
  by_cases hz : f x = 0
  · simp [radialDivergence,radialTest,radialDrift,hz]
  have hx' : x ≠ 0 := (hp.1 hx).2
  have hd := hb hs hc hn he hγ x hx hx' (hr x hx hz) t
  have h := radial_cut_value hL hf hell (hp.1 hx).1 (hn x hx).1 (he x hx).1 (he x hx).2 t
  have ha : |radialCutA F N e t x| ≤ L⁻¹ := by rw [abs_of_pos (hL.trans_le h.1)]; exact h.2
  have hj : |⟪x,N x⟫| ≤ ‖x‖ := by
    simpa only [(hn x hx).1,mul_one] using abs_real_inner_le_norm x (N x)
  obtain ⟨ho,hu⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have ht := full_turn_trace_bound hs hx hc hn ho hu
  have hh := (radial_speed_sq (n := N) hx' (hn x hx).1).1
  have heq : radialTest S N (radialCutA F N e t) f x =
      radialCutA F N e t x * radialTest S N (fun _ => 1) f x := by
    unfold radialTest
    ring
  rw [radialDivergence,heq]
  exact radial_divergence_cost (f := f x) (norm_nonneg x) (gapBaseCurvature_nonneg S x)
    (inv_nonneg.mpr hL.le) ha hd hh hj ht _

end RemovableSingularityLean.StableRemoval
