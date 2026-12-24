/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnMoment
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated errors in the radial and Stokes formulas

§7. The tilt bound supplies the factor √θ in the mixed
normal-height error. The terms involving position cost the support radius.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure

/-- Sum of the position, quadratic curvature, cut-off and tilt errors. -/
@[expose] noncomputable def radialCost (S : Set E3) (N : E3 → E3) (f : E3 → ℝ)
    (x : E3) : ℝ :=
  let v := ‖x‖ * gapBaseCurvature S x
  f x^2 * ‖x‖ * (1+v) + f x^2 * v^2 +
    |f x| * (‖x‖ * ‖gapBaseGradient S f x‖) * v + f x^2 * |⟪x,N x⟫ / ‖x‖| * v

private theorem radial_cost_point {f r R u v h q : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hR : f ≠ 0 → r ≤ R) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * (f^2 * r * (1+v) + f^2*v^2 + |f| * u*v + f^2*|h| * v) ≤
      2*q*R*f^2 + 3*(u^2 + f^2*v^2) + q^2*(f^2*h^2) := by
  by_cases hz : f = 0
  · simp only [hz,zero_pow (by decide : 2 ≠ 0),abs_zero,zero_mul,mul_zero,
      add_zero,zero_add]
    positivity
  have ha := mul_le_mul_of_nonneg_left (hR hz) (show 0 ≤ q*f^2 by positivity)
  have hb := mul_le_mul_of_nonneg_left
    (show 2*r*v ≤ r + v^2 by linarith only [sq_nonneg (r-v),mul_le_of_le_one_right hr hr'])
    (show 0 ≤ q*f^2 by positivity)
  have hc := mul_le_of_le_one_left (show 0 ≤ f^2*v^2 by positivity) hq'
  have hu := mul_le_of_le_one_left (sq_nonneg u) hq'
  have hd := mul_nonneg hq (sq_nonneg (u - |f| * v))
  rw [sub_sq,mul_pow,sq_abs] at hd
  have he := mul_nonneg (sq_nonneg f) (sq_nonneg (q*|h| - v))
  rw [sub_sq,mul_pow,sq_abs] at he
  linarith only [ha,hb,hc,hu,hd,he,mul_nonneg hr (show 0 ≤ q*f^2 by positivity),
    sq_nonneg u,show 0 ≤ f^2*v^2 by positivity,show 0 ≤ q^2*(f^2*h^2) by positivity]

theorem radial_cost_bound {S : Set E3} {N : E3 → E3} {f : E3 → ℝ} {θ R A : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (ht : 0 < θ) (ht' : θ ≤ 1) (hR : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ R)
    (hm : (∫ x in S, f x^2 ∂μ) = 1)
    (he : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2) :
    IntegrableOn (radialCost S N f) S μ ∧
    ‖∫ x in S, radialCost S N f x ∂μ‖ ≤ 2*R + (1+4*|A|)*Real.sqrt θ*θ := by
  let q := Real.sqrt θ
  have hq : 0 < q := Real.sqrt_pos.mpr ht
  have hq' : q ≤ 1 := Real.sqrt_le_one.mpr ht'
  have heq : q^2 = θ := Real.sq_sqrt ht.le
  obtain ⟨hiM,hiH,hiE,htilt⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht.le ht'
  have hS := measurableSet_gap_surface hs
  have hnn (x : E3) : 0 ≤ radialCost S N f x := by
    have := gapBaseCurvature_nonneg S x
    unfold radialCost
    dsimp only
    positivity
  have hmeas : AEStronglyMeasurable (radialCost S N f) ((μ).restrict S) := by
    have hf := hl.choose_spec.continuousOn
    have hr : ContinuousOn (fun x : E3 => ‖x‖) S := continuous_norm.continuousOn
    have hκ := continuousOn_gapBaseCurvature hs
    have hv := hr.mul hκ
    have hh := ((continuousOn_id.inner (𝕜 := ℝ) hc).div hr fun _ hx =>
      norm_ne_zero_iff.mpr (show _ ≠ 0 from (hp.1 hx).2)).abs
    have hgrad : AEStronglyMeasurable (fun x => ‖x‖*‖gapBaseGradient S f x‖)
        ((μ).restrict S) := by
      have h := Real.continuous_sqrt.comp_aestronglyMeasurable
        (hiE.aestronglyMeasurable.sub ((((hf.pow 2).mul (hr.pow 2)).mul
          (hκ.pow 2)).aestronglyMeasurable hS))
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      change Real.sqrt (‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
        f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 -
        f x^2 * ‖x‖^2 * gapBaseCurvature S x^2) = _
      rw [add_sub_cancel_right,← mul_pow,Real.sqrt_sq (by positivity)]
    exact ((((((hf.pow 2).mul hr).mul (continuousOn_const.add hv)).add
        ((hf.pow 2).mul (hv.pow 2))).aestronglyMeasurable hS).add
      (((hf.abs.aestronglyMeasurable hS).mul hgrad).mul (hv.aestronglyMeasurable hS))).add
      ((((hf.pow 2).mul hh).mul hv).aestronglyMeasurable hS)
  have hi := ((hiM.const_mul (2*q*R)).add (hiE.const_mul 3)).add (hiH.const_mul θ)
  have hub : ∀ᵐ x ∂(μ).restrict S, q * radialCost S N f x ≤
      2*q*R*f x^2 + 3*(‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
        f x^2 * ‖x‖^2 * gapBaseCurvature S x^2) + θ*(f x^2 * (⟪x,N x⟫/‖x‖)^2) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hu := radial_cost_point (norm_nonneg x) (mem_ball_zero_iff.mp (hp.1 hx).1).le
      (hR _ hx) hq.le hq' (u := ‖x‖ * ‖gapBaseGradient S f x‖)
      (v := ‖x‖ * gapBaseCurvature S x) (h := ⟪x,N x⟫/‖x‖)
    simp only [mul_pow,← mul_assoc,heq] at hu
    simpa only [radialCost,mul_pow,← mul_assoc] using hu
  have hj : IntegrableOn (fun x => q * radialCost S N f x) S μ := by
    refine hi.mono' (hmeas.const_mul q) ?_
    filter_upwards [hub] with x hx
    rwa [Real.norm_of_nonneg (mul_nonneg hq.le (hnn x))]
  have hi' : IntegrableOn (radialCost S N f) S μ := by
    unfold IntegrableOn
    simpa only [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul] using hj.const_mul q⁻¹
  refine ⟨hi',?_⟩
  have hu := integral_mono_ae hj hi hub
  rw [integral_const_mul,integral_add' ((hiM.const_mul _).add (hiE.const_mul _)) (hiH.const_mul _),
    integral_add' (hiM.const_mul _) (hiE.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hm] at hu
  rw [hm] at htilt
  rw [Real.norm_of_nonneg (integral_nonneg hnn)]
  apply le_of_mul_le_mul_left _ hq
  have he' := he.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _))
  change _ ≤ q * (2*R + (1+4*|A|)*q*θ)
  rw [show q * (2*R + (1+4*|A|)*q*θ) = 2*q*R+(1+4*|A|)*q^2*θ by ring,heq]
  linarith only [hu,htilt,he']

theorem radial_cost_small {ι : Type*} {p : Filter ι} {θ R : ι → ℝ} {f : ι → E3 → ℝ}
    {S : Set E3} {N : E3 → E3} {A : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hθ : Tendsto θ p (𝓝 0)) (hr : R =o[p] θ)
    (hfamily : ∀ᶠ i in p, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ S, f i y ≠ 0 → ‖y‖ ≤ R i) ∧
      (∫ x in S, f i x^2 ∂μ) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * (θ i)^2) :
    (∀ᶠ i in p, IntegrableOn (radialCost S N (f i)) S μ) ∧
      (fun i => ∫ x in S, radialCost S N (f i) x ∂μ) =o[p] θ := by
  let c := 1+4*|A|
  have hq : (fun i => Real.sqrt (θ i)) =o[p] (fun _ => (1:ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa only [Real.sqrt_zero] using hθ.sqrt)
  have he : (fun i => c * Real.sqrt (θ i) * θ i) =o[p] θ := by
    simpa only [one_mul] using (hq.const_mul_left c).mul_isBigO (isBigO_refl θ p)
  have hh : ∀ᶠ i in p, IntegrableOn (radialCost S N (f i)) S μ ∧
      ‖∫ x in S, radialCost S N (f i) x ∂μ‖ ≤ 2*R i + c*Real.sqrt (θ i)*θ i := by
    filter_upwards [hfamily,hθ.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
    obtain ⟨ht,hl,hk,hR,hm,hE⟩ := hi
    exact radial_cost_bound hs hp hc hn hl hk ht hi'.le hR hm hE
  refine ⟨hh.mono fun _ h => h.1,IsBigO.trans_isLittleO (IsBigO.of_bound' ?_)
    ((hr.const_mul_left 2).add he)⟩
  filter_upwards [hh] with i hi
  exact hi.2.trans (Real.le_norm_self _)

end RemovableSingularityLean.StableRemoval
