/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnAngular
public import RemovableSingularityLean.StableRemoval.FullTurnCut
import RemovableSingularityLean.LocalGeometry.ChartHorizontalReverse
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Closing the angular estimate with the graph cutoff

§7. Choose the permissible endpoint threshold, the
terminal modulus and the logarithmic gap constant uniformly. Apply
the Hardy inequality to the original test. The gap test uses the
actual intrinsic cutoff and the same height as the endpoint estimate.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "U" => ball (0 : E3) 1
local notation "T" => (2 * π)

private theorem full_turn_first_partials {F : E3 → E3 → ℝ} {x n : E3} {B : ℝ} (hB : 0 ≤ B)
    (hc : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hm : mixed_derivatives_bounded (N := E3) F x n B) :
    ‖fderiv ℝ (fun y => F y n) x‖ ≤ B ∧ ‖fderiv ℝ (F x) n‖ ≤ B := by
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt
  let A := fderiv ℝ (Function.uncurry F) (x,n)
  have h₁ : HasFDerivAt (fun y => F y n) (A.comp (ContinuousLinearMap.inl ℝ E3 E3)) x :=
    hd.comp (g := Function.uncurry F) x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x n)
  have h₂ : HasFDerivAt (F x) (A.comp (ContinuousLinearMap.inr ℝ E3 E3)) n :=
    hd.comp (g := Function.uncurry F) n (hasFDerivAt_prodMk_right (𝕜 := ℝ) x n)
  rw [h₁.fderiv,h₂.fderiv]
  constructor
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hB fun w hw => ?_
    have h := (ordered_mixed_of_mixed_derivatives_bounded hc hm (fun _ => w) (fun _ => hw)).1
    rw [iteratedFDeriv_one_apply] at h
    exact h
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hB fun w hw => ?_
    have h := (ordered_mixed_of_mixed_derivatives_bounded hc hm (fun _ => w) (fun _ => hw)).2.1
    rw [iteratedFDeriv_one_apply] at h
    exact h

theorem full_turn_cancellation {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ b C Q : ℝ, b ∈ Ioc (0:ℝ) (1/65536) ∧ 0 ≤ C ∧ 0 < Q ∧
    ∀ {S k : Set E3} {Φ : ℝ → E3 → E3} {N : E3 → E3}
      {f : E3 → ℝ} {β : E3 → Cov} {l D E B m α τ : ℝ},
      embedded_surface S → proper_in S (U \ {0}) → stationary F S (U \ {0}) →
      IsCompact k → k ⊆ S → (∃ J, LipschitzOnWith J f S) → HasCompactSupport (S.domRestrict f) →
      (∀ p ∈ closure {x ∈ S | f x ≠ 0}, p ∈ S ∧ k ∈ 𝓝[S] p ∧
        ‖p‖ < min (1/8) (L/L⁻¹)) →
      ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
      Continuous (Function.uncurry Φ) → Φ 0 = id →
      (∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k)) →
      (∀ x ∈ k, ∀ t, Φ t x ∈ k ∧ ‖Φ t x‖ = ‖x‖ ∧
        HasDerivAt (fun s => Φ s x) (tubeCross (N (Φ t x)) (Φ t x)) t) →
      l ∈ Ioc (0:ℝ) 1 → 0 < α → 0 < τ → 0 ≤ B → ContinuousOn β (sphere 0 1) →
      (∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B) →
      (∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖) →
      (∫ x in S, f x^2 ∂μ) ≤ 1 →
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
        f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ E →
      (∫ x in k, f x^2 * min 1 (fullTurnCost S Φ T x)^2 ∂μ) ≤ D →
      (∀ t ∈ Icc 0 T, (∫ x in k, (f (Φ t x) - f x)^2 ∂μ) ≤ D) →
      let G := fullTurnGood S k Φ T l (b*l/128)
      let V := fun x => svShape S N x (tubeCross (N x) x)
      let P := 2*(E + (l⁻¹)^2*D)
      let H := 2*C*(96/(l/2))*Real.sqrt (96/(l/2))
      let J := Q*(2*E + 16*(L⁻¹)^2/L^2*E + 2*(80/fullTurnWidth l b)^2*m)
      (∫ x in k \ G, f x^2 ∂μ) ≤ m →
      |∫ x in k, f x^2 * β (N x) (V x) ∂μ| ≤
        B * (E + P + D + D) + B * (τ⁻¹*E + τ*(2*(m+D))) +
        B * (96*(D + P) + H*(α⁻¹*D + α^3) + 216*(τ⁻¹*D + τ*J)) / T := by
  obtain ⟨C,hC,hang⟩ := full_turn_angular (F := F) hL (fun y hy n hn => (hell y hy n hn).1.1)
    (fun y _ => hh y) hf (fun y hy n hn => (hell y hy n hn).2.2)
  obtain ⟨b,Q,hb,hQ,hgap⟩ := full_turn_gap (by norm_num : (0:ℝ) < 1/8) hL hL'
  refine ⟨b,C,Q,hb,hC,hQ,?_⟩
  intro S k Φ N f β l D E B m α τ hs hp hstat hk hks hlip hsup hband hc hn hφ h0 hP hm
    hl hα hτ hB hβ hβ' hlipβ hmass hE hΔ hD G V P H J hbad
  have h₀ (x) (hx : x ∈ S) : x ≠ 0 := (hp.1 hx).2
  have hcf := hlip.choose_spec.continuousOn
  have hsup' (x) (hx : x ∈ S) (hz : f x ≠ 0) : x ∈ k ∧ ‖x‖ < 1/8 := by
    obtain ⟨_,hk',hr⟩ := hband x (subset_closure ⟨hx,hz⟩)
    exact ⟨mem_of_mem_nhdsWithin hx hk',(lt_min_iff.mp hr).1⟩
  have := full_turn_finite_radial hs hk hks (fun h => h₀ _ (hks h) rfl)
  obtain ⟨hiM,_,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hlip hsup (le_refl 0) zero_le_one
  have hmass' : (∫ x in k, f x^2 ∂μ) ≤ 1 :=
    (setIntegral_mono_set hiM (Eventually.of_forall fun x => sq_nonneg (f x))
      (Eventually.of_forall fun _ h => hks h)).trans hmass
  have hiK : IntegrableOn (fun x => f x^2 * (‖x‖ * gapBaseCurvature S x)^2) k μ :=
    full_turn_integrable hk (((hcf.mono hks).pow 2).mul
      ((continuous_norm.continuousOn.mul ((continuousOn_gapBaseCurvature hs).mono hks)).pow 2))
  have hK : (∫ x in k, f x^2 * (‖x‖ * gapBaseCurvature S x)^2 ∂μ) ≤ E := by
    refine (integral_mono_ae hiK (hiE.mono_set hks) ?_).trans
      ((setIntegral_mono_set hiE (Eventually.of_forall fun _ => by dsimp only; positivity)
        (Eventually.of_forall fun _ h => hks h)).trans hE)
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [mul_pow,← mul_assoc]
      exact le_add_of_nonneg_left (by positivity)
  have hbl := mul_pos hb.1 hl.1
  obtain ⟨a,ha,hresult⟩ := hang hs hp hstat hk hks hcf
    (fun x hx hz => ⟨(hsup' x hx hz).1,(hsup' x hx hz).2.trans (by norm_num)⟩)
    hc hn hφ h0 hP hm hl.1 hb (by linarith only [hbl] : 6*(b*l/128) ≤ b*(l/2))
    (by linarith only [mul_le_of_le_one_right hb.1.le hl.2,hb.1]) hα hτ hB hβ hβ' hlipβ
    hmass' hK hΔ hD hbad
  obtain ⟨χ,hχ,hχ',hflat,heq,hχL,hχK⟩ := full_turn_cut hs hp hc hn hks hφ h0 hm hl hb
    (le_refl (b*l/128)) hlip hsup (fun x h => ⟨(hband x h).1,(hband x h).2.1⟩)
    (fun x hx hz => (hsup' x hx hz).2.le)
  have hU (p) (hp : p ∈ S ∩ closedBall (0:E3) (1/4)) : ball p (2*(1/8)) ⊆ U := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    have h := dist_triangle z p 0
    rw [dist_zero_right,dist_zero_right] at h
    linarith only [h,mem_ball.mp hz,mem_closedBall_zero_iff.mp hp.2]
  obtain ⟨hiR,hiZ,hZ⟩ := hgap (Function.uncurry F) U isOpen_ball hh hf hell hstat
    (fun _ h => (isOpen_ball.sdiff isClosed_singleton).mem_nhds (hp.1 h)) hU hs hp hc hn
    (half_pos hl.1) ⟨hb.1,le_rfl⟩ (hφ.comp (continuous_const.prodMk continuous_id)) ha
    _ hχL hχK
  obtain ⟨hiB,hB'⟩ := full_turn_hardy (F := F) hL (inv_pos.mpr hL)
    (fun x hx n hn => (hell x hx n hn).1) (fun y _ => hh y)
    (fun y hy z hz => (hf y hy z hz).of_le (by norm_num))
    (fun x hx n hn => full_turn_first_partials (inv_nonneg.mpr hL.le)
      (hf x hx n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) (hell x hx n hn).2.1)
    hs hp hstat (r := min (1/8) (L/L⁻¹)) (min_le_min (by norm_num) le_rfl)
    (fun _ h => ⟨(hband _ h).1,mem_ball_zero_iff.mpr (hband _ h).2.2⟩) hlip hsup hiE hE
  have hG := full_turn_good_measurable hs hp hk hks hφ (fun t x hx => (hm x hx t).1)
    T l (b*l/128)
  have hR := full_turn_cut_energy (Y := Φ T) (N := N) (l := l/2) (b := b) hs h₀ hk.measurableSet
    hks hG (fun x hx hz => (hsup' x hx hz).1)
    (fun _ _ => ⟨hlip.choose,S,self_mem_nhdsWithin,hlip.choose_spec⟩)
    hχ hχ' hflat hiM hiB hB' hbad hiE hE hiR
  exact hresult heq hiZ (hZ.trans (mul_le_mul_of_nonneg_left hR hQ.le))

end RemovableSingularityLean.StableRemoval
