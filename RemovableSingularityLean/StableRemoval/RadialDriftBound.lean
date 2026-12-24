/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialMotion
public import RemovableSingularityLean.StableRemoval.RadialFreeze
public import RemovableSingularityLean.StableRemoval.RadialFlux
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of the true divergence drift with the frozen covectors

§7. The trace is estimated with the actual normal and
the two angular errors share one vanishing modulus. The estimate
also holds on the critical set.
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
local notation "Data" => (E3 × E3) × (Fin 2 → E3)

private theorem radial_motion_freeze {F : E3 → E3 → ℝ} {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (f : E3 → ℝ) {x : E3} (hx : x ∈ S) {w : ℝ}
    (hw : let E := fluxOrientedFrame (N x) (e x)
          ‖(fluxLFrame F ((x,N x),E)).toContinuousLinearMap -
            (fluxLFrame F ((0,N x),E)).toContinuousLinearMap‖ +
          ‖(fluxBetaSphere F (x,N x)).toContinuousLinearMap -
            (fluxBetaSphere F (0,N x)).toContinuousLinearMap‖ ≤ w) :
    |f x^2 * radialMotion F S N e x - radialFrozen F S N e f x| ≤
      w * (f x^2 * (‖x‖ * gapBaseCurvature S x)) := by
  let E := fluxOrientedFrame (N x) (e x)
  let A := svShape S N x
  let L := (fluxLFrame F ((x,N x),E)).toContinuousLinearMap -
    (fluxLFrame F ((0,N x),E)).toContinuousLinearMap
  let B := (fluxBetaSphere F (x,N x)).toContinuousLinearMap -
    (fluxBetaSphere F (0,N x)).toContinuousLinearMap
  let κ := gapBaseCurvature S x
  obtain ⟨ho,hu⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have hA (C : Cov) (i) : |C (A (E i))| ≤ ‖C‖ * κ := by
    rw [← Real.norm_eq_abs]
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (full_turn_normal_bound hs hx hc hn (ho.1 i) (hu i)) (norm_nonneg _))
  have hk : 0 ≤ κ := gapBaseCurvature_nonneg S x
  have hsum : |L (A (E 0)) + B (A (E 1))| ≤ w * κ := by
    refine (abs_add_le _ _).trans ((add_le_add (hA L 0) (hA B 1)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hw hk
  have h₀ : 0 ≤ radialSpeed N x := Real.sqrt_nonneg _
  have h₁ : radialSpeed N x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hid : f x^2 * radialMotion F S N e x - radialFrozen F S N e f x =
      (f x^2 * ‖x‖ * radialSpeed N x) * (L (A (E 0)) + B (A (E 1))) := by
    simp only [radialMotion,radialFrozen,radialAngular,map_smul,smul_eq_mul,L,B,
      sub_apply]
    change f x^2 * (‖x‖ * radialSpeed N x *
        (fluxLFrame F ((x,N x),E) (A (E 0)) + fluxBetaSphere F (x,N x) (A (E 1)))) -
      (radialSpeed N x * (f x^2 * (‖x‖ * fluxLFrame F ((0,N x),E) (A (E 0)))) +
        radialSpeed N x * (f x^2 * (‖x‖ * fluxBetaSphere F (0,N x) (A (E 1))))) =
      (f x^2 * ‖x‖ * radialSpeed N x) *
        (fluxLFrame F ((x,N x),E) (A (E 0)) - fluxLFrame F ((0,N x),E) (A (E 0)) +
          (fluxBetaSphere F (x,N x) (A (E 1)) - fluxBetaSphere F (0,N x) (A (E 1))))
    ring
  rw [hid,abs_mul,abs_of_nonneg (show 0 ≤ f x^2 * ‖x‖ * radialSpeed N x by positivity)]
  exact (mul_le_mul (mul_le_of_le_one_right (by positivity) h₁) hsum
    (abs_nonneg _) (by positivity)).trans_eq (by unfold κ; ring)

private theorem radial_drift_weight {r j f g κ M K a t v m : ℝ}
    (hr : 0 < r) (hk : 0 ≤ κ) (hM : 0 < M) (hK : 0 ≤ K) (ha : |a| ≤ K)
    (ht : |t| ≤ 2*κ) (hv : |v - m| ≤ M * (r + |j| * κ)) :
    |f^2 * (v - a*j*t) - f^2*m| ≤
      (M+2*K)*(f^2*r*(1+r*κ) + f^2*(r*κ)^2 + |f| * (r*|g|)*(r*κ) + f^2*|j/r| * (r*κ)) := by
  rw [← mul_sub,sub_right_comm,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_div,abs_of_pos hr,show f^2*(|j|/r)*(r*κ) = f^2*|j| * κ by field_simp]
  have htr : |a*j*t| ≤ K*|j| * (2*κ) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) ht
      (abs_nonneg _) (by positivity)
  have he : f^2*r ≤ f^2*r*(1+r*κ) + f^2*(r*κ)^2 + |f| * (r*|g|)*(r*κ) :=
    ((le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right
        (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hv htr)) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ M+2*K by positivity),
    show 0 ≤ K*f^2*r by positivity]

theorem radial_drift_bound {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0)) :
    ∃ (K : ℝ) (w : ℕ → ℝ), Tendsto w atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 ≤ w i ∧
      ∀ (f : E3 → ℝ), (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ R i) → ∀ x ∈ S,
        |radialDrift S N e (radialA F N e) f x - radialFrozen F S N e f x| ≤
          K * radialCost S N f x + w i * (f x^2 * (‖x‖ * gapBaseCurvature S x)) := by
  have h₁ := fun y hy n hn => (hell y hy n hn).2.2
  obtain ⟨M,hM,hm⟩ := radial_coefficient_bound hL hf h₁
  obtain ⟨w,hw,hfrozen⟩ := radial_freeze hL hf h₁ hR
  have hs' := massStationary.of_open (isOpen_ball.sdiff isClosed_singleton) hp.1 hstat
  refine ⟨M+2*L⁻¹,w,hw,?_⟩
  filter_upwards [hfrozen,hR.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hi'
  refine ⟨hi.1,?_⟩
  intro f hfr x hx
  by_cases hz : f x = 0
  · simp [radialDrift,radialFrozen,radialAngular,radialCost,hz]
  have hr : x ∈ closedBall (0:E3) (1/2) := mem_closedBall_zero_iff.mpr ((hfr x hx hz).trans hi'.le)
  obtain ⟨ho,hu⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have hp' := flux_frames_mem hr (hn x hx).1 ho hu
  have hh' := radial_motion_freeze hs hc hn he f hx (hi.2 _ hp' (hfr x hx hz))
  have hm' := radial_motion_bound hL (fun y hy n hn => (hell y hy n hn).1.1)
    (fun y _ => hh y) hf h₁ hM hm hs hs' hc hn he hγ hx (hp.1 hx).2 hr
  have ha := radial_A_bounds hL hf hell (hp.1 hx).1 (hn x hx).1 (he x hx).1 (he x hx).2
  have ha' : |radialA F N e x| ≤ L⁻¹ := by
    rw [abs_of_pos (hL.trans_le ha.1)]
    exact ha.2
  have hd := radial_drift_weight (g := ‖gapBaseGradient S f x‖) (f := f x)
    (norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)) (gapBaseCurvature_nonneg S x)
    hM (inv_nonneg.mpr hL.le) ha' (full_turn_trace_bound hs hx hc hn ho hu) hm'
  rw [abs_of_nonneg (norm_nonneg _)] at hd
  exact (abs_sub_le _ _ _).trans (add_le_add hd hh')

end RemovableSingularityLean.StableRemoval
