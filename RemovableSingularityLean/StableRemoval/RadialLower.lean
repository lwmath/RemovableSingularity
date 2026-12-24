/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialPhysical
public import RemovableSingularityLean.StableRemoval.RadialWeighted
public import RemovableSingularityLean.StableRemoval.FullTurnMoment
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coercivity of the corrected radial field

§7. Only the component of X along e is needed. The
transverse correction has zero component in this direction.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure

private theorem radial_lower_point {r h v a b P D θ L : ℝ} (hD : 0 ≤ D)
    (hL : 0 < L) (hr : r ≤ θ) (ha : a ≤ b) (hb : L*b^2 ≤ P)
    (hx : |a - Real.sqrt (1-h^2)| ≤ D * (h^2 + v + r)) :
    L/2 ≤ P + L * ((D+1)*h^2 + D^2*v^2 + D*θ) := by
  have hh : 1-h^2 ≤ Real.sqrt (1-h^2) := by
    rcases le_total (1-h^2) 0 with h' | h'
    · exact h'.trans (Real.sqrt_nonneg _)
    have ht := Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg h))
    have hu := mul_le_of_le_one_left (Real.sqrt_nonneg (1-h^2)) ht
    rwa [← sq,Real.sq_sqrt h'] at hu
  have h : 1/2 ≤ b^2 + ((D+1)*h^2 + D^2*v^2 + D*θ) := by
    linarith only [hh,ha,(abs_le.mp hx).1,mul_le_mul_of_nonneg_left hr hD,
      sq_nonneg (b - 1/2),sq_nonneg (D*v - 1/2)]
  linarith only [hb,mul_le_mul_of_nonneg_left h hL.le]

private theorem radial_lower_scalar {r h f g κ a b P D θ L : ℝ} (hD : 0 ≤ D)
    (hL : 0 < L) (hr : f ≠ 0 → r ≤ θ) (ha : a ≤ b) (hb : L*b^2 ≤ P)
    (hx : f ≠ 0 → |a - Real.sqrt (1-h^2)| ≤ D * (h^2 + r*κ + r)) :
    L/2*f^2 ≤ f^2*P +
      L * ((D+1)*(f^2*h^2) + D^2*(r^2*g^2 + f^2*r^2*κ^2) + D*θ*f^2) := by
  by_cases hz : f = 0
  · simp [hz]
    positivity
  have h := radial_lower_point hD hL (hr hz) ha hb (hx hz)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg f),
    show 0 ≤ L * (D^2 * (r^2 * g^2)) by positivity]

theorem radial_X_lower {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ} {D A θ : ℝ} (hD : 0 ≤ D)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (ht : 0 < θ) (ht' : θ ≤ 1) (hR : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ θ)
    (hm : (∫ x in S, f x^2 ∂μ) = 1)
    (hE : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2)
    (hx : ∀ x ∈ S, f x ≠ 0 →
      |⟪e x,radialX F S N e x⟫ - radialSpeed N x| ≤
        D * ((⟪x,N x⟫ / ‖x‖)^2 + ‖x‖ * gapBaseCurvature S x + ‖x‖))
    (hX : MemLp (radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y))
      f (radialX F S N e)) 2 ((μ).restrict S)) :
    L/2 ≤ ‖hX.toLp _‖ ^ 2 +
      L * ((D+1)*((1+A)*θ) + D^2*(A*θ^2) + D*θ) := by
  obtain ⟨hiM,hiH,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht.le ht'
  have htilt := full_turn_tilt_normalized hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht ht' hm hE
  let Y := hX.toLp _
  have hiY := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) Y Y
  have hi₁ := (hiH.const_mul (D+1)).add (hiE.const_mul (D^2))
  have hi₂ := (hi₁.add (hiM.const_mul (D*θ))).const_mul L
  have hu := integral_mono_ae (hiM.const_mul (L/2)) (hiY.add hi₂) (by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),hX.coeFn_toLp] with x hxS hxY
    have hu := (hn x hxS).1
    have hg := hf _ (hp.1 hxS).1 _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    have hp' := (hell _ (hp.1 hxS).1 _ hu).2.2
    have hv := radial_X_tangent F e hs hc hn hxS
    obtain ⟨ho,hu'⟩ := flux_oriented_frame hu (he x hxS).1 (he x hxS).2
    change L/2 * f x^2 ≤ ⟪hX.toLp _ x,hX.toLp _ x⟫ +
      L * ((D+1) * (f x^2 * (⟪x,N x⟫ / ‖x‖)^2) + D^2 * (‖x‖^2 *
        ‖gapBaseGradient S f x‖^2 + f x^2 * ‖x‖^2 * gapBaseCurvature S x^2) + D*θ * f x^2)
    have hid := radial_weighted_point (F := F) (n := N)
      (e := fun y => fluxOrientedFrame (N y) (e y))
      («U» := radialX F S N e) (V := radialX F S N e)
      (x := x) hL hg hp' hu ho hu' hv hv f
    rw [hxY,hid]
    have hdir := real_inner_le_norm (e x) (radialX F S N e x)
    rw [(he x hxS).1,one_mul] at hdir
    have hpX : L * ‖radialX F S N e x‖^2 ≤
        joP F (x,N x) (radialX F S N e x) (radialX F S N e x) := hp' _ hv
    exact radial_lower_scalar (h := ⟪x,N x⟫ / ‖x‖) (κ := gapBaseCurvature S x)
      (g := ‖gapBaseGradient S f x‖) hD hL (hR x hxS) hdir hpX (hx x hxS))
  rw [integral_const_mul,integral_add' hiY hi₂,integral_const_mul,
    integral_add' hi₁ (hiM.const_mul _),integral_add' (hiH.const_mul _) (hiE.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hm,mul_one,mul_one,
    ← MeasureTheory.L2.inner_def,real_inner_self_eq_norm_sq] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left htilt (by positivity))
      (mul_le_mul_of_nonneg_left hE (sq_nonneg _))) le_rfl) hL.le))

end RemovableSingularityLean.StableRemoval
