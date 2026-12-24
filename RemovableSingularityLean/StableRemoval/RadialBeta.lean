/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnMoment
public import RemovableSingularityLean.IntrinsicFlux.FluxBetaContinuous
public import Mathlib.Analysis.Asymptotics.Defs
import RemovableSingularityLean.IntrinsicFlux.FluxApproximation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transverse term in the radial derivative at the puncture

§7. Use the actual frame-independent covector at
position zero. It is continuous for a C³ integrand. Fix the smooth
approximation before applying the full turn lemma and control the
error by the normalized mass and energy.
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

private theorem radial_error_point {θ σ r κ f g J : ℝ} (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hJ : |J| ≤ σ*(f^2*(r*κ))) :
    θ * |J| ≤ σ * (θ^2*f^2 + (r^2*g^2 + f^2*r^2*κ^2)) := by
  refine (mul_le_mul_of_nonneg_left hJ hθ.le).trans ?_
  rw [mul_left_comm θ]
  apply mul_le_mul_of_nonneg_left _ hσ
  linarith only [sq_nonneg (r*g),sq_nonneg (θ*f - f*r*κ),sq_nonneg (θ*f),sq_nonneg (f*r*κ)]

/-- A pointwise angular error bounded by σ f² r |A| integrates to
at most σ (1 + |A₀|) θ under the original energy bound A₀ θ². -/
theorem radial_angular_error {S : Set E3} {N : E3 → E3} {f J : E3 → ℝ} {θ σ A : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (ht : 0 < θ) (ht' : θ ≤ 1) (hσ : 0 ≤ σ)
    (hm : (∫ x in S, f x^2 ∂μ) = 1)
    (he : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2)
    (hi : IntegrableOn J S μ)
    (hJ : ∀ x ∈ S, |J x| ≤ σ * (f x^2 * (‖x‖*gapBaseCurvature S x))) :
    |∫ x in S, J x ∂μ| ≤ σ * (1+|A|) * θ := by
  obtain ⟨hiM,_,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht.le ht'
  have hu := integral_mono_ae (hi.abs.const_mul θ)
    (((hiM.const_mul (θ^2)).add hiE).const_mul σ) (by
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
      exact radial_error_point (g := ‖gapBaseGradient S f x‖) ht hσ (hJ x hx))
  rw [integral_const_mul,integral_const_mul,integral_add' (hiM.const_mul (θ^2)) hiE,
    integral_const_mul,hm] at hu
  refine abs_integral_le_integral_abs.trans ?_
  apply le_of_mul_le_mul_left _ ht
  have he' := he.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _))
  exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl he') hσ).trans_eq (by ring))

private theorem radial_beta_change {S : Set E3} {N v : E3 → E3} {f : E3 → ℝ} {σ : ℝ}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (ht : ∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0)
    {β β' : E3 → Cov} (hσ : 0 ≤ σ)
    (hb : ∀ n, ‖n‖ = 1 → ‖β n - β' n‖ ≤ σ) (x : E3) (hx : x ∈ S) :
    let γ := Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2)
    let w := ‖x‖ • svShape S N x (v x)
    |γ * (f x^2 * β (N x) w) - γ * (f x^2 * β' (N x) w)| ≤
      σ * (f x^2 * (‖x‖*gapBaseCurvature S x)) := by
  intro γ w
  have hγ : γ ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hw : ‖w‖ ≤ ‖x‖*gapBaseCurvature S x := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (full_turn_normal_bound hs hx hc hn (ht x hx).1 (ht x hx).2) (norm_nonneg _)
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ γ from Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hγ).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),← sub_apply,
    ← Real.norm_eq_abs,mul_left_comm σ]
  exact mul_le_mul_of_nonneg_left
    (((β (N x)-β' (N x)).le_of_opNorm_le (hb _ (hn _ hx).1) w).trans
      (mul_le_mul_of_nonneg_left hw hσ)) (sq_nonneg _)

/-- The β term in the split of the normal derivative of a.
The covector here is the original one, with position fixed at zero. -/
theorem radial_beta {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {ι : Type*} {p : Filter ι} {θ : ι → ℝ} {f : ι → E3 → ℝ}
    {S : Set E3} {N v : E3 → E3} {A C η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hv : AEStronglyMeasurable v ((μ).restrict S))
    (ht : ∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0)
    (hγ : ∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • v x) = tubeCross (N x) x)
    (hη : 0 < η) (hθ : Tendsto θ p (𝓝 0))
    (hfamily : ∀ᶠ i in p, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹)) ∧
      (∫ x in S, f i x^2 ∂μ) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * (θ i)^2)
    (hmoment : ∀ᶠ i in p,
      (∫ x in S, f i x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂μ) ≤ C) :
    let J := fun i x => Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2) *
      (f i x^2 * fluxBetaSphere F (0,N x) (‖x‖ • svShape S N x (v x)))
    (∀ᶠ i in p, IntegrableOn (J i) S μ) ∧ (fun i => ∫ x in S, J i x ∂μ) =o[p] θ := by
  intro J
  let β := fun n => (fluxBetaSphere F (0,n)).toContinuousLinearMap
  have h₀ : (0:E3) ∈ closedBall 0 (1/2) := mem_closedBall_self (by norm_num)
  have hcβ : ContinuousOn β (sphere 0 1) :=
    (flux_beta_continuous hL hf (fun y hy n hn => (hell y hy n hn).2.2)).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨h₀,hx⟩)
  obtain ⟨K,hK⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hcβ
  have hu : ∀ᶠ i in p, θ i ≤ 1 :=
    (hθ.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hint : ∀ᶠ i in p, IntegrableOn (J i) S μ := by
    filter_upwards [hfamily,hu] with i hi hi'
    obtain ⟨hp',hlip,hk,_,hm,hE⟩ := hi
    exact (full_turn_gamma hs hp (isOpen_ball.sdiff isClosed_singleton) (fun h => h.2 rfl)
      hc hn hlip hk hp' hi' hm hE hv ht hcβ (abs_nonneg K)
      (fun n hn' => (hK n (mem_sphere_zero_iff_norm.mpr hn')).trans (le_abs_self K))).2.1
  refine ⟨hint,isLittleO_iff.mpr ?_⟩
  intro ε hε
  let σ := ε / 2 / (1 + |A|)
  have hσ : 0 < σ := by unfold σ; positivity
  obtain ⟨M,hM,happrox⟩ := flux_approximation hL (fun y _ => hh y) hf
    (fun y hy n hn => (hell y hy n hn).2.2)
  obtain ⟨_,B,_,_,_,hB,_,hB',_⟩ := happrox σ hσ
  let b := fun n => B (0,n)
  have hb : ContDiff ℝ ∞ b := hB.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨D,hD⟩ := (hb.contDiffOn (s := closedBall 0 1)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hbound (n) (hn' : ‖n‖ = 1) := hB' (0,n) ⟨h₀,mem_sphere_zero_iff_norm.mpr hn'⟩
  have hlip (n n' : E3) (hn' : ‖n‖ = 1) (hn'' : ‖n'‖ = 1) :
      ‖b n - b n'‖ ≤ max M D.val * ‖n-n'‖ := by
    have h := hD.dist_le_mul n (mem_closedBall_zero_iff.mpr hn'.le)
      n' (mem_closedBall_zero_iff.mpr hn''.le)
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨hJ,hlim,_⟩ := full_turn_moment hL hL' hh hf hell hs hp hstat hc hn hv ht hγ
    (hM.le.trans (le_max_left _ D.val)) hb.continuous.continuousOn
    (fun n hn' => (hbound n hn').2.1.trans (le_max_left _ _)) hlip hη hθ hfamily hmoment
  let I := fun i x => Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2) *
      (f i x^2 * b (N x) (‖x‖ • svShape S N x (v x)))
  have hsmall : (fun i => ∫ x in S, I i x ∂μ) =o[p] θ :=
    (isLittleO_iff_tendsto' (hfamily.mono fun _ h h' => (h.1.ne' h').elim)).mpr hlim
  have hd (n) (hn' : ‖n‖ = 1) : ‖b n - β n‖ ≤ σ :=
    (hbound n hn').2.2.2.trans (by linarith only [hσ])
  filter_upwards [hfamily,hu,hJ,hint,hsmall.def (half_pos hε)] with i hi hi' hji hji' hle
  obtain ⟨hp',hlip',hk,_,hm,hE⟩ := hi
  have herr := radial_angular_error hs hp hc hn hlip' hk hp' hi' hσ.le hm hE
    (Integrable.sub (show IntegrableOn (I i) S μ from hji.2.1) hji')
    (fun x hx => radial_beta_change (f := f i) hs hc hn ht hσ.le hd x hx)
  rw [integral_sub' hji.2.1 hji',show σ*(1+|A|) = ε/2 from
    div_mul_cancel₀ _ (by positivity)] at herr
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp'.le] at hle ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hle).1,(abs_le.mp herr).2],
    by linarith only [(abs_le.mp hle).2,(abs_le.mp herr).1]⟩

end RemovableSingularityLean.StableRemoval
