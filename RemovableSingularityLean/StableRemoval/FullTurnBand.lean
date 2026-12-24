/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnCancellation
import RemovableSingularityLean.IntrinsicFlux.FluxSupport
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An angular estimate on the whole surface

§7. Enclose the compact support strictly
inside an invariant band. The time grid depends only on the fixed
relative radius l and T = 2π, independently of the test and its energy.
The coefficient of the energy in the bad mass bound can depend on l.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open IntrinsicFlux
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "U" => ball (0 : E3) 1
local notation "T" => (2 * π)

private theorem full_turn_inner_radius {S : Set E3} {f : E3 → ℝ} (hp : proper_in S (U \ {0}))
    (hc : HasCompactSupport (S.domRestrict f))
    (hr : ∀ p ∈ closure {x ∈ S | f x ≠ 0}, p ∈ S ∧ ‖p‖ < 1/8) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/4 ∧ ∀ p ∈ closure {x ∈ S | f x ≠ 0},
      S ∩ (closedBall (0:E3) (1/4) \ ball (0:E3) r) ∈ 𝓝[S] p := by
  let K := closure {x ∈ S | f x ≠ 0}
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := (flux_support_compact hc).exists_isMinOn h continuous_norm.continuousOn
    have hpos := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 (hr x hx).1).2)
    refine ⟨‖x‖/2,half_pos hpos,by linarith only [(hr x hx).2],?_⟩
    intro p hp'
    have h₁ : ‖x‖ / 2 < ‖p‖ := (half_lt_self hpos).trans_le (hmin hp')
    have h₂ : ‖p‖ < 1/4 := (hr p hp').2.trans (by norm_num)
    have ht : Tendsto (fun y : E3 => ‖y‖) (𝓝[S] p) (𝓝 ‖p‖) :=
      continuous_norm.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds h₁),
      ht.eventually (gt_mem_nhds h₂)] with y hy hy₁ hy₂
    exact ⟨hy,mem_closedBall_zero_iff.mpr hy₂.le,
      fun h' => (not_lt.mpr hy₁.le) (mem_ball_zero_iff.mp h')⟩
  exact ⟨1/8,by norm_num,by norm_num,fun p hp' => (h ⟨p,hp'⟩).elim⟩

/-- Error after one complete turn. The inputs M and E are upper bounds for
the mass at twice the fixed relative radius and the original radial energy.
The auxiliary positive parameters α and τ are free. -/
@[expose] noncomputable def fullTurnAngularBound (L l b C Q B n M E α τ : ℝ) : ℝ :=
  let D := 2*T^2*E
  let m := ((b*l/128)^2)⁻¹ * D + n * (2 * (M + D))
  let P := 2*(E + (l⁻¹)^2*D)
  let H := 2*C*(96/(l/2))*Real.sqrt (96/(l/2))
  let J := Q*(2*E + 16*(L⁻¹)^2/L^2*E + 2*(80/fullTurnWidth l b)^2*m)
  B * (E + P + D + D) + B * (τ⁻¹*E + τ*(2*(m+D))) +
    B * (96*(D + P) + H*(α⁻¹*D + α^3) + 216*(τ⁻¹*D + τ*J)) / T

/-- Eliminate the flow, good set and normal graph from the estimate. -/
theorem full_turn_band {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ b C Q : ℝ, b ∈ Ioc (0:ℝ) (1/65536) ∧ 0 ≤ C ∧ 0 < Q ∧
    ∀ l ∈ Ioc (0:ℝ) 1, ∃ n : ℕ,
    ∀ {S : Set E3} {N : E3 → E3} {f : E3 → ℝ} {β : E3 → Cov} {E B M α τ : ℝ},
      embedded_surface S → proper_in S (U \ {0}) → stationary F S (U \ {0}) →
      (∃ J, LipschitzOnWith J f S) → HasCompactSupport (S.domRestrict f) →
      (∀ p ∈ closure {x ∈ S | f x ≠ 0}, p ∈ S ∧ ‖p‖ < min (1/8) (L/L⁻¹)) →
      ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
      0 < α → 0 < τ → 0 ≤ B → ContinuousOn β (sphere 0 1) →
      (∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B) →
      (∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖) →
      (∫ x in S, f x^2 ∂μ) ≤ 1 →
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
        f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ E →
      (∫ x in {x ∈ S | relativeCurvatureRadius S x < 2*l}, f x^2 ∂μ) ≤ M →
      |∫ x in S, f x^2 * β (N x) (svShape S N x (tubeCross (N x) x)) ∂μ| ≤
        fullTurnAngularBound L l b C Q B n M E α τ := by
  obtain ⟨b,C,Q,hb,hC,hQ,h⟩ := full_turn_cancellation hL hL' hh hf hell
  refine ⟨b,C,Q,hb,hC,hQ,?_⟩
  intro l hl
  obtain ⟨grid,hgrid,hgrid'⟩ := full_turn_grid T hl.1
  refine ⟨grid.card,?_⟩
  intro S N f β E B M α τ hs hp hstat hlip hsup hsmall hc hn hα hτ hB hβ hβ' hlipβ
    hmass hE hM
  obtain ⟨r,hr,hrR,hk'⟩ := full_turn_inner_radius hp hsup
    (fun p hx => ⟨(hsmall p hx).1,(lt_min_iff.mp (hsmall p hx).2).1⟩)
  let k := S ∩ (closedBall (0:E3) (1/4) \ ball (0:E3) r)
  have hk : IsCompact k := hp.isCompact_inter_annulus hr (by norm_num)
  have hks : k ⊆ S := inter_subset_left
  have h₀ : (0:E3) ∉ k := fun he => (hp.1 (hks he)).2 rfl
  obtain ⟨Φ,h0,hφ,_,_,hp',hd⟩ := full_turn_preserving hs hp hc hn hr hrR (by norm_num)
  have hP := fun t => (hp' t).2
  have hm := fun x (hx : x ∈ k) t =>
    And.intro (hd x hx t).1 (And.intro (hd x hx t).2.1 (hd x hx t).2.2.1)
  have hT : 0 < T := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨hΔ,hV⟩ := full_turn_weighted_orbit hs hk hks h₀ hc hn hT hφ.continuous h0
    (fun t x hx => (hm x hx t).1) hP (fun x hx t => (hm x hx t).2.2) hlip hsup
  obtain ⟨hiM,_,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun he => he.2 rfl) hc hn hlip hsup (le_refl 0) zero_le_one
  have he := (setIntegral_mono_set hiE
    (Eventually.of_forall fun x => by dsimp only; positivity)
    (Eventually.of_forall (fun _ hx => hks hx))).trans hE
  have hd' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*T^2 by positivity)
  have htr := fun t ht => (hV t ht).trans hd'
  have hε : 0 < b*l/128 := div_pos (mul_pos hb.1 hl.1) (by norm_num)
  have hε' : b*l/128 ≤ 1 := by linarith only [mul_le_of_le_one_right hb.1.le hl.2,hb.2]
  have hbad := full_turn_bad_mass hs hp hk hks hn hφ.continuous hm hP
    (hlip.choose_spec.continuousOn.mono hks) hε hε' hgrid hgrid' (hΔ.trans hd') htr
  have hm' : (∫ x in {x ∈ k | relativeCurvatureRadius S x < 2*l}, f x^2 ∂μ) ≤ M := by
    refine (setIntegral_mono_set (IntegrableOn.mono_set hiM
      (show {x ∈ S | relativeCurvatureRadius S x < 2*l} ⊆ S from fun _ hx => hx.1))
      (Eventually.of_forall fun x => sq_nonneg (f x)) ?_).trans hM
    exact Eventually.of_forall fun _ hx => ⟨hks hx.1,hx.2⟩
  have hbad' := hbad.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hm' le_rfl) zero_le_two) (by positivity)))
  let I := fun x => f x^2 * β (N x) (svShape S N x (tubeCross (N x) x))
  have heq : (∫ x in k, I x ∂μ) = ∫ x in S, I x ∂μ := by
    have hu : (∫ x in k, I x ∂(μ).restrict S) = ∫ x in S, I x ∂μ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx h'
      have hz : f x = 0 := by
        by_contra hn'
        exact h' (mem_of_mem_nhdsWithin hx (hk' x (subset_closure ⟨hx,hn'⟩)))
      simp only [I,hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
    rwa [Measure.restrict_restrict hk.measurableSet,inter_eq_left.mpr hks] at hu
  change |∫ x in S, I x ∂μ| ≤ _
  rw [← heq]
  exact h hs hp hstat hk hks hlip hsup
    (fun p hx => ⟨(hsmall p hx).1,hk' p hx,(hsmall p hx).2⟩)
    hc hn hφ.continuous h0 hP hm hl hα hτ hB hβ hβ' hlipβ hmass hE (hΔ.trans hd') htr hbad'

end RemovableSingularityLean.StableRemoval
