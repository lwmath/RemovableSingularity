/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteTravel
public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import RemovableSingularityLean.RemovalCriteria.WhiteLiftVelocity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Length and tilt on the radial band

§3. Reparametrize the actual flow by radius. The derivative
of each tangent projection is estimated in local equations, so
the estimates need no choice of normal along an entire annulus.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace NNReal

variable {S : Set E3} {hs : embedded_surface S} {x y : E3} {R ε : ℝ}

private theorem radius_path (h : whiteTravel hs R x y) :
    ∃ γ : ℝ → E3, γ ‖x‖ = x ∧ γ ‖y‖ = y ∧
      ∀ t ∈ Icc ‖x‖ ‖y‖, whiteTravel hs R x (γ t) ∧ ‖γ t‖ = t ∧ (∀ᶠ u in 𝓝 t, γ u ∈ S) ∧
        HasDerivAt γ (t • whiteVelocity hs (γ t)) t := by
  obtain ⟨I, α, ho, hi, hx, hy, hx', hy', ha⟩ := h
  let q := fun t : ℝ => t ^ 2 / 2
  refine ⟨α ∘ q, hx', hy', ?_⟩
  intro t ht
  have ht0 := (norm_nonneg _).trans ht.1
  have hq : q t ∈ I := hi.ordConnected.out hx hy
    ⟨div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht.1 2) (by norm_num),
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 ht.2 2) (by norm_num)⟩
  have hd : HasDerivAt q t t := by
    simpa [q, sq, two_mul] using
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (2 : ℝ))
  obtain ⟨_, he, hd'⟩ := ha _ hq
  refine ⟨⟨I, α, ho, hi, hx, ?_, hx', ?_, ha⟩, ?_⟩
  · rw [Function.comp_apply, he]
    exact hq
  · rw [Function.comp_apply, he]
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) ht0).mp
    ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp he), ?_, hd'.scomp t hd⟩
  filter_upwards [hd.continuousAt (ho.mem_nhds hq)] with u hu
  exact (ha _ hu).1.1

private theorem radius_speed (ht : 0 < ‖x‖)
    (hl : 1 / 2 < ‖surfaceProjection hs x x‖ / ‖x‖) :
    ‖‖x‖ • whiteVelocity hs x‖ ≤ 2 := by
  have h := (lt_div_iff₀ ht).mp hl
  have hp : 0 < ‖surfaceProjection hs x x‖ := lt_trans (by positivity) h
  rw [whiteVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), sq, mul_inv, mul_assoc (‖surfaceProjection hs x x‖)⁻¹,
    inv_mul_cancel₀ hp.ne', mul_one, ← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

private theorem projection_speed {γ : ℝ → E3} {t : ℝ}
    (hm : ∀ᶠ u in 𝓝 t, γ u ∈ S)
    (hd : HasDerivAt γ (t • whiteVelocity hs (γ t)) t) (v : E3) :
    ∃ w, HasDerivAt (fun u => surfaceProjection hs (γ u) v) w t ∧
      ‖w‖ ≤ 2 * ‖v‖ * (gapBaseCurvature S (γ t) * ‖t • whiteVelocity hs (γ t)‖) := by
  have ht := hm.self_of_nhds
  obtain ⟨f, hf⟩ := hs _ ht
  let N := gapLocalNormal f ∘ γ
  let d := t • whiteVelocity hs (γ t)
  let a := fderiv ℝ (gapLocalNormal f) (γ t) d
  have hk : fderiv ℝ f (γ t) d = 0 := by
    unfold d whiteVelocity
    rw [surfaceProjection_of_equation hs ht hf, map_smul, map_smul,
      show fderiv ℝ f (γ t) ((fderiv ℝ f (γ t)).ker.starProjection (γ t)) = 0 from
        (fderiv ℝ f (γ t)).ker.starProjection_apply_mem _, smul_zero, smul_zero]
  have ha := norm_normal_deriv_le_curvature hs ht hf hk
  have hn := (gap_local_normal_eventually hf).self_of_nhds
  have hN : HasDerivAt N a t :=
    (hn.1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd
  have hu : ‖N t‖ = 1 := hn.2.1
  have hD := (hasDerivAt_const t v).sub
    (((hasDerivAt_const t v).inner ℝ hN).smul hN)
  simp only [inner_zero_left, add_zero, zero_sub] at hD
  refine ⟨_, hD.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hm, hd.continuousAt.eventually (gap_local_normal_eventually hf)] with u hu' hg
    obtain ⟨φ, hφ⟩ := normal_chart_of_equation hu' hg.2.2.1 hg.2.1 hg.2.2.2
    exact hφ.project hs v
  rw [norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hu, mul_one]
  have h₁ := norm_inner_le_norm v (N t) (𝕜 := ℝ)
  rw [hu, mul_one] at h₁
  calc
    _ ≤ ‖v‖ * ‖a‖ + ‖v‖ * ‖a‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) (norm_inner_le_norm _ _)
    _ = 2 * ‖v‖ * ‖a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- A relative estimate valid even when the ratio of the radii is
unbounded. Multiplying it by the smaller radius gives a uniform
height estimate all the way down to the puncture. -/
theorem white_radial_segment (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R : ℝ} {x y : E3}, whiteTravel hs R x y →
      ‖x‖ ≤ ‖y‖ → ‖y‖ < δ →
      (∃ γ : ℝ → E3, γ ‖x‖ = x ∧ γ ‖y‖ = y ∧
        (∀ t ∈ Icc ‖x‖ ‖y‖, whiteTravel hs R x (γ t) ∧ γ t ∈ S ∧ ‖γ t‖ = t ∧
          HasDerivAt γ (t • whiteVelocity hs (γ t)) t ∧ ‖t • whiteVelocity hs (γ t)‖ ≤ 2) ∧
        LipschitzOnWith 2 γ (Icc ‖x‖ ‖y‖) ∧
        eVariationOn γ (Icc ‖x‖ ‖y‖) ≤ ENNReal.ofReal (2 * (‖y‖ - ‖x‖))) ∧
      ‖surfaceProjection hs y - surfaceProjection hs x‖ ≤ ε * (‖y‖ - ‖x‖) / ‖x‖ := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.Eventually.and ((white_radial_angle hs hp hdec).1.eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
      (hdec.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))))
  refine ⟨δ, hδ, ?_⟩
  intro R x y h hxy hy
  obtain ⟨γ, hx', hy', hg⟩ := radius_path h
  have hx : 0 < ‖x‖ := by
    have hm := (hg _ (left_mem_Icc.mpr hxy)).2.2.1.self_of_nhds
    rw [hx'] at hm
    exact norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hm).2)
  have he (t : ℝ) (ht : t ∈ Icc ‖x‖ ‖y‖) :
      ‖t • whiteVelocity hs (γ t)‖ ≤ 2 ∧ gapBaseCurvature S (γ t) ≤ ε / 4 / ‖x‖ := by
    obtain ⟨_, hr, hm, _⟩ := hg t ht
    have hz : γ t ∈ ball (0 : E3) δ := mem_ball_zero_iff.mpr
      (hr.le.trans_lt (ht.2.trans_lt hy))
    obtain ⟨hl, hc⟩ := hsmall ⟨hz, hm.self_of_nhds⟩
    constructor
    · have hv := radius_speed (hs := hs) (x := γ t) ((hx.trans_le ht.1).trans_eq hr.symm) hl
      rw [hr] at hv
      exact hv
    · rw [le_div_iff₀ hx, mul_comm]
      exact (mul_le_mul_of_nonneg_right (ht.1.trans hr.ge)
        (gapBaseCurvature_nonneg _ _)).trans hc.le
  constructor
  · have hl : LipschitzOnWith 2 γ (Icc ‖x‖ ‖y‖) :=
      (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t => t • whiteVelocity hs (γ t))
        (fun t ht => (hg t ht).2.2.2.hasDerivWithinAt)
        (fun t ht => by exact_mod_cast (he t ht).1)
    refine ⟨γ, hx', hy', fun t ht =>
      ⟨(hg t ht).1, (hg t ht).2.2.1.self_of_nhds, (hg t ht).2.1,
        (hg t ht).2.2.2, (he t ht).1⟩, hl, ?_⟩
    have hb := hl.comp_eVariationOn_le (show MapsTo id (Icc ‖x‖ ‖y‖) (Icc ‖x‖ ‖y‖) from
      fun _ h => h)
    rw [eVariationOn_id_Icc, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)] at hb
    simpa using hb
  have hdiff := sub_nonneg.mpr hxy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let F := fun t => surfaceProjection hs (γ t) v
  let C := 2 * ‖v‖ * (ε / 4 / ‖x‖ * 2)
  have hd (t) (ht : t ∈ Icc ‖x‖ ‖y‖) :
      HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ C := by
    obtain ⟨w, hw, hw'⟩ := projection_speed (hg t ht).2.2.1 (hg t ht).2.2.2 v
    rw [show deriv F t = w from hw.deriv]
    exact ⟨hw, hw'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (he t ht).2 (he t ht).1 (norm_nonneg _) (by positivity)) (by positivity))⟩
  have hb := (convex_Icc ‖x‖ ‖y‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := deriv F) (fun t ht => (hd t ht).1.hasDerivWithinAt)
    (fun t ht => (hd t ht).2) (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  simp only [F, hy', hx', Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hb
  exact hb.trans_eq (by unfold C; field_simp; ring)

/-- On a factor-four band near the puncture every radial flow segment
has length at most twice its radius increment, and the actual tangent
projections at its endpoints differ by arbitrarily little. This applies
also when the containing regular window has a much larger radius. -/
theorem white_radial_band (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R : ℝ} {x y : E3}, whiteTravel hs R x y →
      ‖x‖ ≤ ‖y‖ → ‖y‖ ≤ 4 * ‖x‖ → ‖y‖ < δ →
      (∃ γ : ℝ → E3, γ ‖x‖ = x ∧ γ ‖y‖ = y ∧
        (∀ t ∈ Icc ‖x‖ ‖y‖, whiteTravel hs R x (γ t) ∧ γ t ∈ S ∧ ‖γ t‖ = t ∧
          HasDerivAt γ (t • whiteVelocity hs (γ t)) t ∧ ‖t • whiteVelocity hs (γ t)‖ ≤ 2) ∧
        LipschitzOnWith 2 γ (Icc ‖x‖ ‖y‖) ∧
        eVariationOn γ (Icc ‖x‖ ‖y‖) ≤ ENNReal.ofReal (2 * (‖y‖ - ‖x‖))) ∧
      ‖surfaceProjection hs y - surfaceProjection hs x‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := white_radial_segment hs hp hdec (show 0 < ε / 3 by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro R x y htr hxy hyx hy
  obtain ⟨hg, hv⟩ := h htr hxy hy
  refine ⟨hg, hv.trans ?_⟩
  obtain ⟨_, _, _, _, hq, _, he, _, hγ⟩ := htr
  have hx : x ∈ S := he ▸ (hγ _ hq).1.1
  rw [div_le_iff₀ (norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2))]
  linarith only [mul_le_mul_of_nonneg_left hyx hε.le]

end RemovableSingularityLean.RemovalCriteria
