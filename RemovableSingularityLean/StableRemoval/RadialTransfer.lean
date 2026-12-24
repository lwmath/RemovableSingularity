/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialSubstitution
public import RemovableSingularityLean.StableRemoval.RadialLower
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substituting the radial derivative in the weighted pairing

§7. With squared cutoff defect
at most θ⁴, the substitution costs at most a constant times θ√θ.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure

private theorem radial_transfer_scalar {A D θ δ E H J : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1)
    (hD : 0 ≤ D) (hδ : δ ≤ θ^4) (hE : E ≤ A*θ^2) (hH : H ≤ (1+A)*θ)
    (hj : θ * Real.sqrt θ * J ≤
      D * (7*δ + 25*θ*E + θ^2*H + 2*θ^3*1)) :
    J ≤ D * (10+26*|A|) * Real.sqrt θ * θ := by
  have he := hE.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _))
  have hh := hH.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) (le_abs_self A)) ht.le)
  have he' : E ≤ |A| * θ^2 := he
  have hh' : H ≤ (1+|A|)*θ := hh
  have hu : 7*δ + 25*θ*E + θ^2*H + 2*θ^3*1 ≤ (10+26*|A|)*θ^3 := by
    linarith only [hδ,mul_le_mul_of_nonneg_left ht' (show 0 ≤ θ^3 by positivity),
      mul_le_mul_of_nonneg_left he' ht.le,mul_le_mul_of_nonneg_left hh' (sq_nonneg θ)]
  apply le_of_mul_le_mul_left _ (show 0 < θ * Real.sqrt θ by positivity)
  refine hj.trans ((mul_le_mul_of_nonneg_left hu hD).trans_eq ?_)
  rw [show θ * Real.sqrt θ * (D * (10+26*|A|) * Real.sqrt θ * θ) =
    D * (10+26*|A|) * θ^2 * Real.sqrt θ ^ 2 by ring,Real.sq_sqrt ht.le]
  ring

theorem radial_transfer {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e Γ : E3 → E3} {f : E3 → ℝ} {D A θ : ℝ} (hD : L⁻¹ ≤ D)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (ht : 0 < θ) (ht' : θ ≤ 1) (hR : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ θ)
    (hm : (∫ x in S, f x^2 ∂μ) = 1)
    (hE : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2)
    (hδ : IntegrableOn (radialDefect S f Γ) S μ)
    (hδ' : (∫ x in S, radialDefect S f Γ x ∂μ) ≤ θ^4)
    (htest : IntegrableOn (radialTest S N (radialA F N e) f) S μ)
    (hΓ : ∀ x ∈ S, ⟪N x,Γ x⟫ = 0)
    (hY : MemLp (radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y))
      f Γ) 2 ((μ).restrict S))
    (hZ : MemLp (radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y))
      f (radialX F S N e)) 2 ((μ).restrict S))
    (hX : ∀ x ∈ S, f x ≠ 0 →
      |joP F (x,N x) (Γ x) (radialX F S N e x) -
        radialA F N e x * ⟪Γ x, ‖x‖⁻¹ • svProj (N x) x⟫| ≤
        D * ‖Γ x‖ * ((⟪x,N x⟫/‖x‖)^2 + ‖x‖*gapBaseCurvature S x + ‖x‖)) :
    |(∫ x in S, f x^2 * joP F (x,N x) (Γ x) (radialX F S N e x) ∂μ) -
      (∫ x in S, radialTest S N (radialA F N e) f x ∂μ)| ≤
        D * (10+26*|A|) * Real.sqrt θ * θ := by
  obtain ⟨hiM,hiH,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht.le ht'
  have htilt := full_turn_tilt_normalized hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht ht' hm hE
  have hD' := (inv_nonneg.mpr hL.le).trans hD
  have hI : IntegrableOn
      (fun x => f x^2 * joP F (x,N x) (Γ x) (radialX F S N e x)) S μ := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hY.toLp _) (hZ.toLp _)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),hY.coeFn_toLp,hZ.coeFn_toLp]
      with x hx hxY hxZ
    have hu := (hn x hx).1
    have hg := hf _ (hp.1 hx).1 _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    obtain ⟨ho,hu'⟩ := flux_oriented_frame hu (he x hx).1 (he x hx).2
    rw [hxY,hxZ]
    exact radial_weighted_point (F := F) (n := N)
      (e := fun y => fluxOrientedFrame (N y) (e y)) («U» := Γ) (V := radialX F S N e)
      (x := x) hL hg (hell _ (hp.1 hx).1 _ hu).2.2 hu ho hu' (hΓ x hx)
      (radial_X_tangent F e hs hc hn hx) f
  rw [← integral_sub hI htest]
  refine abs_integral_le_integral_abs.trans (radial_transfer_scalar ht ht' hD' hδ' hE htilt ?_)
  have hi₀ := (hδ.const_mul 7).add (hiE.const_mul (25*θ))
  have hi₁ := hi₀.add (hiH.const_mul (θ^2))
  have hi₂ := hi₁.add (hiM.const_mul (2*θ^3))
  have hu := integral_mono_ae (((Integrable.sub hI htest).abs).const_mul (θ * Real.sqrt θ))
    (hi₂.const_mul D) (by
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
      have hh := radial_A_bounds hL hf hell (hp.1 hx).1 (hn x hx).1 (he x hx).1 (he x hx).2
      have ha := (abs_of_pos (hL.trans_le hh.1)).le.trans (hh.2.trans hD)
      exact radial_substitution_point ht ht' hD' (show x ≠ 0 from (hp.1 hx).2)
        (hn x hx).1 (hR x hx) ha (hX x hx))
  rw [integral_const_mul,integral_const_mul,integral_add' hi₁ (hiM.const_mul _),
    integral_add' hi₀ (hiH.const_mul _),integral_add' (hδ.const_mul _) (hiE.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,hm] at hu
  exact hu

end RemovableSingularityLean.StableRemoval
