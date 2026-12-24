/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDecay
import RemovableSingularityLean.FiniteGenus.Sard
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Radial critical points in White's argument

§3. In any normal graph, the Hessian of half the squared radius
differs from the metric by at most the radius times the curvature.
A common small window therefore contains only nondegenerate minima
as critical points.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)
-- Regard the real inner product as a bilinear map, with both slots linear.
local notation "g₀" => (id (α := Plane →L[ℝ] Plane →L[ℝ] ℝ) (innerSL ℝ))
variable {S : Set E3} {x n : E3} {φ : Plane → E3}

private theorem white_chart_acceleration (hs : embedded_surface S)
    (h : normal_chart S x n φ) (v w : Plane) :
    ‖fderiv ℝ (fderiv ℝ φ) 0 v w‖ ≤ gapBaseCurvature S x * ‖v‖ * ‖w‖ := by
  have hx : φ 0 ∈ S := h.2.2.2.1.self_of_nhds
  obtain ⟨f, hf⟩ := hs _ hx
  let N := gapLocalNormal f ∘ φ
  have hc := h.2.2.1
  have hd := hc.differentiableAt (by norm_num)
  have he := gap_local_normal_eventually hf
  have hN := he.self_of_nhds.1.differentiableAt one_ne_zero
  have hu : ‖N 0‖ = 1 := he.self_of_nhds.2.1
  have hz : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
    (h.2.2.2.1.and (hc.continuousAt.eventually hf.2.2)).mono fun _ hy => hy.2.mp hy.1
  have ht : ∀ᶠ a in 𝓝 0, ∀ b, ⟪N a, fderiv ℝ φ a b⟫ = 0 := by
    filter_upwards [hc.eventually (by norm_num), hc.continuousAt.eventually he,
      hz.fderiv (𝕜 := ℝ)] with a ha ha' hzero b
    rw [fderiv_comp _ (ha'.2.2.1.1.contDiffAt.differentiableAt (by norm_num))
      (ha.differentiableAt (by norm_num)), fderiv_const_apply] at hzero
    exact (ha'.2.2.2 _).mp (DFunLike.congr_fun hzero b)
  have h' : normal_chart S x (N 0) φ := by
    rcases h.unit_normal_sign hu ht.self_of_nhds with hsign | hsign
    · rwa [hsign]
    · rw [hsign]
      exact h.neg
  have hv := (he.self_of_nhds.2.2.2 _).mpr (ht.self_of_nhds v)
  have hb := norm_normal_deriv_le_curvature hs hx hf hv
  obtain ⟨i, hi, _⟩ := h.2.2.2.2.2.1
  rw [h'.shape_identity (ν := N) rfl (hN.comp 0 hd) ht, norm_smul, hu, mul_one,
    Real.norm_eq_abs, abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [show N = gapLocalNormal f ∘ φ from rfl, fderiv_comp _ hN hd,
    ContinuousLinearMap.comp_apply, hi w, i.norm_map]
  rw [h.2.1, hi, i.norm_map] at hb
  rw [h.2.1, hi]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg w)

private theorem white_radial_derivative (x : E3) : HasFDerivAt f₀ (innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 : ℝ)⁻¹
  rw [two_smul, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul] at h
  simpa only [div_eq_inv_mul] using h

private theorem white_radial_hessian (h : normal_chart S x n φ) (v w : Plane) :
    fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v w =
      ⟪x, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ + ⟪v, w⟫ := by
  have hc := h.2.2.1
  have hd := hc.differentiableAt (by norm_num)
  have hg := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : fderiv ℝ (f₀ ∘ φ) =ᶠ[𝓝 0]
      fun a => ((innerSL ℝ (E := E3) ∘ φ) a).comp (fderiv ℝ φ a) := by
    filter_upwards [hc.eventually (by norm_num)] with a ha
    have ha' := (ha.differentiableAt (by norm_num)).hasFDerivAt
    exact ((white_radial_derivative _).comp a ha').fderiv
  have hD := ((innerSL ℝ (E := E3)).hasFDerivAt.comp 0 hd.hasFDerivAt).clm_comp hg.hasFDerivAt
  rw [he.fderiv_eq, hD.fderiv]
  change ⟪φ 0, fderiv ℝ (fderiv ℝ φ) 0 v w⟫ + ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = _
  obtain ⟨i, hi, _⟩ := h.2.2.2.2.2.1
  rw [h.2.1, hi, hi, i.inner_map_map]

/-- The error in the radial Hessian at the center of any normal chart,
in operator norm. -/
theorem white_radial_hessian_bound (hs : embedded_surface S) (h : normal_chart S x n φ) :
    ‖fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 - g₀‖ ≤ ‖x‖ * gapBaseCurvature S x := by
  have hK := mul_nonneg (norm_nonneg x) (gapBaseCurvature_nonneg S x)
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg v)) fun w => ?_
  change ‖fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v w - ⟪v, w⟫‖ ≤ _
  rw [white_radial_hessian h, add_sub_cancel_right, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_assoc ‖x‖ _ ‖v‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (white_chart_acceleration hs h v w) (norm_nonneg x)

/-- The convergence to the metric is uniform over all normal charts at a
point, without any continuous choice of coordinates along the surface. -/
theorem white_radial_hessian_decay (hs : embedded_surface S)
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[S] 0, ∀ n φ, normal_chart S x n φ →
      ‖fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 - g₀‖ < ε := by
  filter_upwards [hdec.eventually (gt_mem_nhds hε)] with x hx n φ h
  exact (white_radial_hessian_bound hs h).trans_lt hx

private theorem white_min_chart {g : Plane → ℝ} (hc : ContDiffAt ℝ 2 g 0)
    (hz : fderiv ℝ g 0 = 0)
    (hh : ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) 0 v v) :
    ∀ᶠ v in 𝓝 0, v ≠ 0 → g 0 < g v ∧ fderiv ℝ g v ≠ 0 := by
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp : ∀ᶠ v in 𝓝 0, v ≠ 0 → 0 < fderiv ℝ g v v := by
    filter_upwards [hd.hasFDerivAt.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 4)] with v hv hne
    rw [hz, sub_zero, sub_zero] at hv
    have h := ContinuousLinearMap.le_of_opNorm_le _ hv v
    rw [sub_apply, Real.norm_eq_abs, mul_assoc, ← sq] at h
    linarith only [(abs_le.mp h).1, hh v, sq_pos_of_pos (norm_pos_iff.mpr hne)]
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.mp (hp.and (hc.eventually (by norm_num)))
  filter_upwards [ball_mem_nhds (0 : Plane) hr] with v hv hne
  refine ⟨?_, fun he => ((hball v hv).1 hne).ne' (DFunLike.congr_fun he v)⟩
  let γ := fun t : ℝ => t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ ball (0 : Plane) r := by
    rw [mem_ball_zero_iff, show γ t = t • v from rfl, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (mem_ball_zero_iff.mp hv)
  have hc' : ContinuousOn (g ∘ γ) (Icc 0 1) := fun t ht =>
    ((hball _ (hm t ht)).2.continuousAt.comp (hγ t).continuousAt).continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc' (by
    rw [interior_Icc]
    intro t ht
    obtain ⟨hpos, hreg⟩ := hball _ (hm t (Ioo_subset_Icc_self ht))
    have hder := (hreg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have htv := hpos (smul_ne_zero ht.1.ne' hne)
    rw [show γ t = t • v from rfl, map_smul, smul_eq_mul] at htv
    rw [hder.deriv]
    exact (mul_pos_iff_of_pos_left ht.1).mp htv)
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simpa only [Function.comp_apply, γ, zero_smul, one_smul] using h

private theorem white_min_surface (h : normal_chart S x n φ)
    (hg : ∀ᶠ v in 𝓝 0, v ≠ 0 → (f₀ ∘ φ) 0 < (f₀ ∘ φ) v) :
    ∀ᶠ y in 𝓝[S] x, y ≠ x → ‖x‖ < ‖y‖ := by
  obtain ⟨Q, _, hQ⟩ := h.2.2.2.2.1
  have ht : Tendsto (fun y => Q (y - x)) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => Q (y - x)) :=
      Q.continuous.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, map_zero] using hc.tendsto x
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hQ.and (ht.eventually hg))]
    with y hy hh hne
  have he := hh.1 hy
  have hne' : Q (y - x) ≠ 0 := fun hz => hne (he.symm.trans (by rw [hz, h.2.1]))
  have hlt := hh.2 hne'
  simp only [Function.comp_apply, h.2.1, he] at hlt
  apply (sq_lt_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  linarith only [hlt]

private theorem white_hessian_positive {H : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (hH : ‖H - g₀‖ < 1 / 2) :
    (∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ H v v) ∧ Function.Injective H := by
  have hh (v : Plane) : 1 / 2 * ‖v‖ ^ 2 ≤ H v v := by
    have h := ((H - g₀) v).le_of_opNorm_le ((H - g₀).le_of_opNorm_le hH.le v) v
    change ‖H v v - ⟪v, v⟫‖ ≤ 1 / 2 * ‖v‖ * ‖v‖ at h
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_assoc, ← sq] at h
    linarith only [(abs_le.mp h).1]
  refine ⟨hh, (injective_iff_map_eq_zero H).mpr fun v hv => ?_⟩
  by_contra hne
  have hp := (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (sq_pos_of_pos (norm_pos_iff.mpr hne))).trans_le (hh v)
  rw [hv, zero_apply] at hp
  exact hp.false

/-- §3. Up to a common regular radius below one, the Hessian
is uniformly positive and has trivial kernel in every
normal chart. The critical points of half the squared radius are strict
local minima of the radius on the whole surface. The critical set is
locally finite, with no assertion of finiteness at the puncture. -/
theorem white_radial_minima (hs : embedded_surface S)
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ regular_radius S 0 R ∧
      (∀ x ∈ S ∩ closedBall (0 : E3) R, ∀ n φ, normal_chart S x n φ →
        (∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v) ∧
        Function.Injective (fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0)) ∧
      (∀ x ∈ surface_critical S 0 R f₀, ∀ᶠ y in 𝓝[S] x, y ≠ x → ‖x‖ < ‖y‖) ∧
      ∀ x ∈ S ∩ closedBall (0 : E3) R, ∃ V ∈ 𝓝[S ∩ closedBall (0 : E3) R] x,
        (surface_critical S 0 R f₀ ∩ V).Finite := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (white_radial_hessian_decay hs hdec (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨R, hR, hR', hreg⟩ := exists_regular_radius_between hs 0 (lt_min hr zero_lt_one)
  let W := S ∩ closedBall (0 : E3) R
  let Z := surface_critical S 0 R f₀
  have hh (x : E3) (hx : x ∈ W) (n φ) (h : normal_chart S x n φ) :=
    white_hessian_positive (hball ⟨closedBall_subset_ball (lt_min_iff.mp hR').1 hx.2, hx.1⟩ n φ h)
  have hc : ContDiff ℝ 2 f₀ := (contDiff_norm_sq ℝ).div_const 2
  have hd (x : E3) := (white_radial_derivative x).differentiableAt
  have step (x : E3) (hx : x ∈ W) :
      (x ∈ Z → ∀ᶠ y in 𝓝[S] x, y ≠ x → ‖x‖ < ‖y‖) ∧
      ∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite := by
    obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx.1
    have hg : ContDiffAt ℝ 2 (f₀ ∘ φ) 0 := hc.contDiffAt.comp 0 h.2.2.1
    have he := h.critical_iff hs hx (hd x)
    by_cases hz : x ∈ Z
    · have hmin := white_min_chart hg (he.mp hz) (hh x hx n φ h).1
      refine ⟨fun _ => white_min_surface h (hmin.mono fun _ hv hne => (hv hne).1),
        h.local_finite (fun y _ => hd y) ?_⟩
      exact hmin.mono fun _ hv heq => Classical.byContradiction fun hne => (hv hne).2 heq
    · have hne := mt he.mpr hz
      have ht := hg.continuousAt_fderiv (by norm_num)
      exact ⟨fun ht' => (hz ht').elim, h.local_finite (fun y _ => hd y)
        ((ht.eventually_ne hne).mono fun _ hv heq => (hv heq).elim)⟩
  exact ⟨R, hR, (lt_min_iff.mp hR').2, hreg, hh, fun x hx => (step x hx.1).1 hx,
    fun x hx => (step x hx).2⟩

end RemovableSingularityLean.RemovalCriteria
