/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialBeta
public import RemovableSingularityLean.StableRemoval.RadialPhysical
public import RemovableSingularityLean.IntrinsicFlux.FluxApproximation
public import RemovableSingularityLean.IntrinsicFlux.FluxLContinuous
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing a covector on the radial member of the polar frame

§7. Both measurable choices at the critical set give
the same vanishing integrand. On the regular set only an operator
norm bound is used for the error.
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
/-- The angular term tested on the radial tangent. The position
argument of the covector is frozen at the puncture. -/
@[expose] noncomputable def radialAngular (S : Set E3) (N e : E3 → E3)
    (f : E3 → ℝ) (B : Data → Cov) (x : E3) : ℝ :=
  radialSpeed N x * (f x^2 * B ((0,N x),fluxOrientedFrame (N x) (e x))
    (‖x‖ • svShape S N x (e x)))

private theorem radial_angular_point {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ}
    {B : Data → Cov} {K : ℝ} (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) {x : E3} (hx : x ∈ S)
    (he : ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0) (hK : 0 ≤ K)
    (hb : ‖B ((0,N x),fluxOrientedFrame (N x) (e x))‖ ≤ K) :
    |radialAngular S N e f B x| ≤ K * (f x^2 * (‖x‖ * gapBaseCurvature S x)) := by
  let w := ‖x‖ • svShape S N x (e x)
  have hw : ‖w‖ ≤ ‖x‖ * gapBaseCurvature S x := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (full_turn_normal_bound hs hx hc hn he.1 he.2)
      (norm_nonneg _)
  have hγ : radialSpeed N x ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  rw [radialAngular,abs_mul,abs_of_nonneg (show 0 ≤ radialSpeed N x from Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hγ).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),← Real.norm_eq_abs,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (((B _).le_of_opNorm_le hb w).trans
    (mul_le_mul_of_nonneg_left hw hK)) (sq_nonneg _)

theorem radial_angular_integrable {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ}
    {B : Data → Cov} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (hB : ContinuousOn B fluxFrames) : IntegrableOn (radialAngular S N e f B) S μ := by
  classical
  let p := fun x => (((0:E3),N x),fluxOrientedFrame (N x) (e x))
  have hS := measurableSet_gap_surface hs
  have hp' (x) (hx : x ∈ S) : p x ∈ fluxFrames := by
    have hu := (hn x hx).1
    obtain ⟨ho,ht⟩ := flux_oriented_frame hu (he x hx).1 (he x hx).2
    exact flux_frames_mem (mem_closedBall_self (by norm_num)) hu ho ht
  have hc' : Continuous (fun q : E3 × E3 => (((0:E3),q.1),fluxOrientedFrame q.1 q.2)) := by
    refine (continuous_const.prodMk continuous_fst).prodMk (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_snd
    exact (tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd
  have hbp : AEStronglyMeasurable (B ∘ p) ((μ).restrict S) := by
    have hpM : AEStronglyMeasurable p ((μ).restrict S) :=
      hc'.comp_aestronglyMeasurable ((hc.aestronglyMeasurable hS).prodMk hme)
    have hmeas := hB.measurable_piecewise (continuousOn_const (c := (0 : Cov)))
      flux_frames_compact.measurableSet
    refine (hmeas.comp_aemeasurable hpM.aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    simp only [Function.comp_apply,piecewise_eq_of_mem _ _ _ (hp' x hx)]
  obtain ⟨hiM,_,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk zero_le_one le_rfl
  have happ : Continuous (fun p : Cov × (ℝ × ((E3 →L[ℝ] E3) × E3)) =>
      p.1 (p.2.1 • p.2.2.1 p.2.2.2)) :=
    continuous_fst.clm_apply (continuous_snd.fst.smul
      (continuous_snd.snd.fst.clm_apply continuous_snd.snd.snd))
  have hγ : ContinuousOn (radialSpeed N) S :=
    (continuousOn_const.sub (((continuousOn_id.inner (𝕜 := ℝ) hc).div
      continuous_norm.continuousOn (fun _ hx => norm_ne_zero_iff.mpr
        (show _ ≠ 0 from (hp.1 hx).2))).pow 2)).sqrt
  have hi : AEStronglyMeasurable (radialAngular S N e f B) ((μ).restrict S) :=
    (hγ.aestronglyMeasurable hS).mul (hiM.aestronglyMeasurable.mul
      (happ.comp_aestronglyMeasurable (hbp.prodMk (continuous_norm.aestronglyMeasurable.prodMk
        (((full_turn_shape_continuous hs hc hn).aestronglyMeasurable hS).prodMk hme)))))
  obtain ⟨K,hK⟩ := flux_frames_compact.exists_bound_of_continuousOn hB
  refine ((hiM.add hiE).const_mul |K|).mono' hi ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_eq_abs]
  refine (radial_angular_point hs hc hn hx (he x hx) (abs_nonneg K)
    ((hK _ (hp' x hx)).trans (le_abs_self K))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Pi.add_apply]
  have hu := mul_nonneg (sq_nonneg (f x)) (sq_nonneg (1 - ‖x‖ * gapBaseCurvature S x))
  linarith only [hu,sq_nonneg (‖x‖*‖gapBaseGradient S f x‖),sq_nonneg (f x),
    sq_nonneg (f x * ‖x‖ * gapBaseCurvature S x)]

private theorem radial_derivative_continuous {B : Data → Cov} (hB : ContDiff ℝ ∞ B) :
    Continuous (fluxAngularD B) := by
  let g := B ∘ Function.uncurry fluxOrbit
  have hg : ContDiff ℝ ∞ g := hB.comp flux_orbit_smooth
  have he (p : Data) : fluxAngularD B p = fderiv ℝ g (p,0) (0,1) := by
    have hz : HasDerivAt (fun t : ℝ => (p,t)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hz).deriv
  simp_rw [show fluxAngularD B = _ from funext he]
  exact ((hg.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

theorem radial_angular_approx {F : E3 → E3 → ℝ} {S : Set E3} {N e : E3 → E3}
    {f : E3 → ℝ} {θ A σ : ℝ} {B : Data → Cov}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (ht : 0 < θ) (ht' : θ ≤ 1) (hσ : 0 ≤ σ)
    (hm : (∫ x in S, f x^2 ∂μ) = 1)
    (hE : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2)
    (hL : ContinuousOn (fun p => (fluxLFrame F p).toContinuousLinearMap) fluxFrames)
    (hB : ContDiff ℝ ∞ B)
    (happ : ∀ x ∈ S, let p := ((0,N x),fluxOrientedFrame (N x) (e x))
      ‖fluxAngularD B p - (fluxLFrame F p).toContinuousLinearMap‖ ≤ σ) :
    let T := radialAngular S N e f
    let J := T (fun p => (fluxLFrame F p).toContinuousLinearMap)
    let I := T (fluxAngularD B)
    IntegrableOn J S μ ∧ IntegrableOn I S μ ∧
      |(∫ x in S, I x ∂μ) - (∫ x in S, J x ∂μ)| ≤ σ * (1+|A|) * θ := by
  intro T J I
  have hi : IntegrableOn I S μ := radial_angular_integrable hs hp hc hn he hme hl hk
    (radial_derivative_continuous hB).continuousOn
  have hj : IntegrableOn J S μ := radial_angular_integrable hs hp hc hn he hme hl hk hL
  refine ⟨hj,hi,?_⟩
  rw [← integral_sub hi hj]
  refine radial_angular_error hs hp hc hn hl hk ht ht' hσ hm hE (Integrable.sub hi hj) ?_
  intro x hx
  let L' := fun p => (fluxLFrame F p).toContinuousLinearMap
  have h := radial_angular_point (B := fluxAngularD B - L') (f := f)
    hs hc hn hx (he x hx) hσ (happ x hx)
  change |I x - J x| ≤ _
  simp only [I,J,T,L',radialAngular,Pi.sub_apply,sub_apply,mul_sub] at h ⊢
  exact h

end RemovableSingularityLean.StableRemoval
