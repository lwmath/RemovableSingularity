/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Spatial derivatives of smooth flows

Analytic steps for §2. Compare nearby solutions on a common closed
time interval, then compare their difference with the solution of the
variational equation. Both estimates use only the compact reference path.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local derivative bound suffices when the Grönwall estimate precludes
a first exit from the ball where the bound holds. -/
private theorem norm_le_gronwall_until_exit {T b K ε r : ℝ} {f g : ℝ → E}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (g s) (Icc 0 T) s)
    (hg : ∀ s ∈ Icc 0 T, ‖f s‖ < r → ‖g s‖ ≤ K * ‖f s‖ + ε)
    (hb : ‖f 0‖ ≤ b) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hr : gronwallBound b K ε T < r)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖f t‖ ≤ gronwallBound b K ε T := by
  have hc : ContinuousOn f (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  have hbound (u : ℝ) (hu : u ∈ Icc 0 T) (hu' : ∀ s ∈ Ico 0 u, ‖f s‖ < r) :
      ‖f u‖ ≤ gronwallBound b K ε T := by
    have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.2
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f' := g) (hc.mono hsub)
      (fun s hs => ((hd s (hsub (mem_Icc_of_Ico hs))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      hb (fun s hs => hg s (hsub (mem_Icc_of_Ico hs)) (hu' s hs)) u (right_mem_Icc.mpr hu.1)
    rw [sub_zero] at h
    exact h.trans (gronwallBound_mono ((norm_nonneg _).trans hb) hε hK hu.2)
  apply hbound t ht
  intro s hs
  by_contra! hsr
  have hclosed : IsClosed (Icc 0 T ∩ (fun u => ‖f u‖) ⁻¹' Ici r) :=
    hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcomp := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨u, hu, hmin⟩ := hcomp.exists_isLeast ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, hsr⟩
  refine (not_le.mpr ((hbound u hu.1 ?_).trans_lt hr)) hu.2
  intro v hv
  exact lt_of_not_ge fun hv' => hv.2.not_ge (hmin ⟨⟨hv.1, hv.2.le.trans hu.1.2⟩, hv'⟩)

private theorem norm_le_gronwall_symmetric {T b K ε r : ℝ} {f g : ℝ → E}
    (hd : ∀ s ∈ Icc (-T) T, HasDerivWithinAt f (g s) (Icc (-T) T) s)
    (hg : ∀ s ∈ Icc (-T) T, ‖f s‖ < r → ‖g s‖ ≤ K * ‖f s‖ + ε)
    (hb : ‖f 0‖ ≤ b) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hr : gronwallBound b K ε T < r)
    {t : ℝ} (ht : t ∈ Icc (-T) T) : ‖f t‖ ≤ gronwallBound b K ε T := by
  have hT := (abs_nonneg t).trans (abs_le.mpr ht)
  rcases le_total 0 t with hp | hn
  · have hsub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (neg_nonpos.mpr hT) le_rfl
    exact norm_le_gronwall_until_exit (fun s hs => (hd s (hsub hs)).mono hsub)
      (fun s hs => hg s (hsub hs)) hb hK hε hr ⟨hp, ht.2⟩
  · have hm : MapsTo (fun s => -s) (Icc 0 T) (Icc (-T) T) :=
      fun _ hs => ⟨neg_le_neg hs.2, (neg_nonpos.mpr hs.1).trans hT⟩
    have hneg (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt (fun u => f (-u)) (-g (-s)) (Icc 0 T) s := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hd (-s) (hm hs)).scomp s (hasDerivAt_id' s).neg.hasDerivWithinAt hm
    have h := norm_le_gronwall_until_exit hneg
      (fun s hs => by rw [norm_neg]; exact hg _ (hm hs)) (by simpa using hb) hK hε hr
      (show -t ∈ Icc 0 T from ⟨neg_nonneg.mpr hn, neg_le.mpr ht.1⟩)
    simpa only [neg_neg] using h

private theorem exists_uniform_ode_remainder {S : Set E} (hS : IsCompact S)
    {V : E → E} (hV : ContDiff ℝ ∞ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y : E, ‖y - x‖ < r →
      ‖V y - V x - fderiv ℝ V x (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨r, hr, h⟩ := Metric.mem_uniformity_dist.mp <|
    hS.uniformContinuousAt_of_continuousAt (fderiv ℝ V)
      (fun _ _ => (hV.continuous_fderiv (by simp)).continuousAt)
      (Metric.dist_mem_uniformity hε)
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  refine (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hV.differentiable (by simp) z) ?_ (Metric.mem_ball_self hr)
    (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  intro z hz
  have hd : dist (fderiv ℝ V x) (fderiv ℝ V z) < ε :=
    h (a := x) (b := z) (by rwa [dist_comm, ← Metric.mem_ball]) hx
  rw [← dist_eq_norm, dist_comm]
  exact hd.le

private theorem exists_ode_fderiv_bound {T : ℝ} (hT : 0 ≤ T) {V : E → E}
    (hV : ContDiff ℝ ∞ V) {z : ℝ → E} (hz : ContinuousOn z (Icc (-T) T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (-T) T, ‖fderiv ℝ V (z s)‖ ≤ K := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn ⟨0, neg_nonpos.mpr hT, hT⟩
    (((hV.continuous_fderiv (by simp)).comp_continuousOn hz).norm)
  exact ⟨‖fderiv ℝ V (z u)‖, norm_nonneg _, fun _ hs => hu hs⟩

omit [NormedSpace ℝ E] in
private theorem eventually_mul_norm_sub_lt (x : E) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, C * ‖y - x‖ < r := by
  have hc : Continuous (fun y : E => C * ‖y - x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))

/-- The distance to a reference trajectory is bounded by a fixed multiple
of the initial distance, uniformly throughout the common interval. -/
theorem exists_eventually_norm_sub_ode_le {T : ℝ} (hT : 0 ≤ T) {U : Set E} (ho : IsOpen U)
    {x : E} (hx : x ∈ U) {V : E → E} (hV : ContDiff ℝ ∞ V) {Φ : ℝ → E → E}
    (h0 : ∀ y ∈ U, Φ 0 y = y)
    (hz : ∀ y ∈ U, IsIntegralCurveOn (fun s => Φ s y) (fun _ => V) (Icc (-T) T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (-T) T,
      ‖Φ t y - Φ t x‖ ≤ C * ‖y - x‖ := by
  have hc := (hz x hx).continuousOn
  obtain ⟨K, hK, hd⟩ := exists_ode_fderiv_bound hT hV hc
  obtain ⟨r, hr, hR⟩ := exists_uniform_ode_remainder (isCompact_Icc.image_of_continuousOn hc)
    hV zero_lt_one
  let C := Real.exp ((1 + K) * T)
  refine ⟨C, Real.exp_pos _, ?_⟩
  filter_upwards [ho.mem_nhds hx, eventually_mul_norm_sub_lt x C hr] with y hy hy'
  intro t ht
  have hb : gronwallBound ‖y - x‖ (1 + K) 0 T = C * ‖y - x‖ := by
    rw [gronwallBound_ε0, mul_comm]
  rw [← hb]
  refine norm_le_gronwall_symmetric (fun s hs => (hz y hy s hs).sub (hz x hx s hs))
    ?_ (by simp [h0 y hy, h0 x hx]) (add_nonneg zero_le_one hK) le_rfl (hb.trans_lt hy') ht
  intro s hs hsmall
  rw [add_zero, add_mul]
  have h₁ := hR _ ⟨s, hs, rfl⟩ (Φ s y) hsmall
  have h₂ := ((fderiv ℝ V (Φ s x)).le_opNorm (Φ s y - Φ s x)).trans
    (mul_le_mul_of_nonneg_right (hd s hs) (norm_nonneg _))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

private theorem exists_small_gronwall_forcing (K T C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 ≤ d → gronwallBound 0 K (ε * C * d) T ≤ c * d := by
  have h : Continuous (fun ε : ℝ => gronwallBound 0 K (ε * C) T) :=
    (gronwallBound_continuous_ε 0 K T).comp (continuous_id.mul continuous_const)
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), gronwallBound 0 K (ε * C) T < c :=
    h.continuousAt.eventually (gt_mem_nhds (by simpa [gronwallBound_ε0_δ0] using hc))
  obtain ⟨ε, hε, hbound⟩ := he.exists_gt
  refine ⟨ε, hε, fun d hd => ?_⟩
  have hscale : gronwallBound 0 K (ε * C * d) T = gronwallBound 0 K (ε * C) T * d := by
    unfold gronwallBound
    split <;> ring
  exact hscale.trans_le (mul_le_mul_of_nonneg_right hbound.le hd)

private theorem norm_ode_variation_error {K ε : ℝ} {a z v : E} {L : E →L[ℝ] E}
    (hL : ‖L‖ ≤ K) (hR : ‖a - L z‖ ≤ ε) : ‖a - L v‖ ≤ K * ‖z - v‖ + ε := by
  have he : a - L v = L (z - v) + (a - L z) := by
    rw [map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) hR)

/-- A solution of the variational equation along one trajectory gives the
Fréchet derivative in the initial data, also at the two endpoint times. -/
theorem hasFDerivAt_ode_of_variation {T : ℝ} (hT : 0 ≤ T) {U : Set E} (ho : IsOpen U)
    {x : E} (hx : x ∈ U) {V : E → E} (hV : ContDiff ℝ ∞ V) {Φ : ℝ → E → E}
    (h0 : ∀ y ∈ U, Φ 0 y = y)
    (hz : ∀ y ∈ U, IsIntegralCurveOn (fun s => Φ s y) (fun _ => V) (Icc (-T) T))
    {J : ℝ → E →L[ℝ] E} (hi : J 0 = ContinuousLinearMap.id ℝ E)
    (hd : ∀ w : E, ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun s => J s w)
      (fderiv ℝ V (Φ t x) (J t w)) (Icc (-T) T) t) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    HasFDerivAt (Φ t) (J t) x := by
  have hc := (hz x hx).continuousOn
  obtain ⟨K, hK, hA⟩ := exists_ode_fderiv_bound hT hV hc
  obtain ⟨C, hC, hclose⟩ := exists_eventually_norm_sub_ode_le hT ho hx hV h0 hz
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc'
  obtain ⟨ε, hε, hb⟩ := exists_small_gronwall_forcing K T C hc'
  obtain ⟨r, hr, hR⟩ := exists_uniform_ode_remainder (isCompact_Icc.image_of_continuousOn hc)
    hV hε
  filter_upwards [ho.mem_nhds hx, hclose, eventually_mul_norm_sub_lt x C hr] with y hy hcy hy'
  refine le_trans ?_ (hb ‖y - x‖ (norm_nonneg _))
  refine norm_le_gronwall_symmetric
    (fun s hs => ((hz y hy s hs).sub (hz x hx s hs)).sub (hd (y - x) s hs))
    ?_ (by simp [h0 y hy, h0 x hx, hi]) hK
    (mul_nonneg (mul_nonneg hε.le hC.le) (norm_nonneg _)) (lt_add_one _) ht
  intro s hs _
  refine norm_ode_variation_error (hA s hs) ?_
  have hnear := hcy s hs
  have hrem := hR _ ⟨s, hs, rfl⟩ _ (hnear.trans_lt hy')
  rw [mul_assoc]
  exact hrem.trans (mul_le_mul_of_nonneg_left hnear hε.le)

end RemovableSingularityLean.LocalGeometry
