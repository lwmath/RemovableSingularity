/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinBranch
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import RemovableSingularityLean.LocalGeometry.GraphLocalFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Uniqueness at a fixed short travel time

§2. In a fixed graph chart, the endpoint map at small positive
time is locally injective at zero velocity. Affine changes of time give
both its differential at zero and the reduction of short unit rays to
that neighborhood. The radius in this calculation depends on the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {u : E → ℝ} {x : E} {R t : ℝ}

/-- The endpoint at a scaled velocity is obtained by changing the time
along the original ray, whenever both solutions stay in the chart. -/
private theorem graph_endpoint_rescale {I : Set ℝ} {c : ℝ} {z w : ℝ → E × E}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (ht : 0 < t) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hzU : ∀ s ∈ I, (z s).1 ∈ U) (hm : MapsTo (fun s => s * c) (Icc 0 t) I)
    (hw : IsIntegralCurveOn w (fun _ => graphSpray u) (Icc 0 t))
    (hwU : ∀ s ∈ Icc 0 t, (w s).1 ∈ U)
    (h0 : w 0 = ((z 0).1, c • (z 0).2)) :
    (w t).1 = (z (t * c)).1 := by
  have hc := graphSpray_affine hz hm (fun _ _ => (hasDerivAt_mul_const c).hasDerivWithinAt)
  have he := eqOn_graph_integralCurve hd ho hu (convex_Icc 0 t) hw hc hwU
    (fun s hs => hzU _ (hm hs)) (left_mem_Icc.mpr ht.le) (by rwa [zero_mul])
  have hend := congrArg Prod.fst (he (right_mem_Icc.mpr ht.le))
  exact hend

/-- Radial differentiation computes the derivative of the endpoint map
at zero velocity from the defining equation of the flow. -/
private theorem graph_endpoint_radial {F : E → E}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (ht : 0 < t) (hR : t < R)
    (hflow : ∀ᶠ v in 𝓝 (0 : E), ∃ z : ℝ → E × E, z 0 = (x, v) ∧ (z t).1 = F v ∧
      IsIntegralCurveOn z (fun _ => graphSpray u) (Icc (-R) R) ∧
      ∀ s ∈ Icc (-R) R, (z s).1 ∈ U) :
    ∀ᶠ v in 𝓝 (0 : E), HasDerivAt (fun c : ℝ => F (c • v)) (t • v) 0 := by
  have hr := ht.trans hR
  have hI : Icc 0 t ⊆ Icc (-R) R := Icc_subset_Icc (neg_nonpos.mpr hr.le) hR.le
  filter_upwards [hflow] with v hv
  obtain ⟨z, h0, _, hz, hzU⟩ := hv
  have hd0 := (hz 0 (hI (left_mem_Icc.mpr ht.le))).hasDerivAt
    (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
  have hv0 : HasDerivAt (fun s => (z s).1) v 0 := by
    refine ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hd0).congr_deriv ?_
    change (z 0).2 = v
    rw [h0]
  have hlim : Tendsto (fun c : ℝ => c • v) (𝓝 0) (𝓝 (0 : E)) := by
    have h : Tendsto (fun c : ℝ => c • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      continuousAt_id.smul continuousAt_const
    rwa [zero_smul] at h
  refine (hv0.scomp_of_eq 0 (hasDerivAt_const_mul t) (mul_zero t).symm).congr_of_eventuallyEq ?_
  filter_upwards [hlim.eventually hflow, Icc_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one]
    with c h hc
  obtain ⟨w, hw0, hwF, hw, hwU⟩ := h
  have hm : MapsTo (fun s => s * c) (Icc 0 t) (Icc (-R) R) := by
    intro s hs
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right hs.1 (abs_le.mpr hc)).trans (hs.2.trans hR.le)
  exact hwF.symm.trans (graph_endpoint_rescale hd ho hu ht hz hzU hm (hw.mono hI)
    (fun _ hs => hwU _ (hI hs)) (by rw [hw0, h0]))

/-- The derivative agrees on a neighborhood of zero with multiplication by
the fixed time. These two linear maps therefore agree everywhere. -/
private theorem graph_endpoint_left_inverse {F : E → E} (ht : 0 < t)
    (hF : ContDiffAt ℝ 1 F 0)
    (hdir : ∀ᶠ v in 𝓝 (0 : E), HasDerivAt (fun c : ℝ => F (c • v)) (t • v) 0) :
    ∃ G : E → E, ∀ᶠ v in 𝓝 0, G (F v) = v := by
  let D : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')
  have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have he : ⇑(fderiv ℝ F 0) =ᶠ[𝓝 0] ⇑(D : E →L[ℝ] E) := by
    filter_upwards [hdir] with v hv
    have hc : HasDerivAt (fun c : ℝ => c • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact (hd.comp_hasDerivAt_of_eq 0 hc (zero_smul ℝ v).symm).unique hv
  have hD : fderiv ℝ F 0 = (D : E →L[ℝ] E) := by
    simpa only [ContinuousLinearMap.fderiv] using he.fderiv_eq (𝕜 := ℝ)
  exact ⟨_, (hF.hasStrictFDerivAt (hd.congr_fderiv hD) one_ne_zero).eventually_left_inverse⟩

/-- For sufficiently short positive travel times, two unit rays with
the same initial point, endpoint and travel time agree on the segment. -/
theorem exists_injective_unit_time (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hx : x ∈ U) :
    ∃ δ > 0, ∀ {T : ℝ} {y : E} {z w : ℝ → E × E}, 0 < T → T < δ →
      IsUnitGraphRay u U x y T z → IsUnitGraphRay u U x y T w → EqOn z w (Icc 0 T) := by
  have hm : MapsTo Prod.fst {(x, (0 : E))} U := by
    rintro _ rfl
    exact hx
  obtain ⟨W, _, R, Ψ, hW, hsub, _, _, hBU, hR, h0, hz, hB, _, hF, _, _⟩ :=
    exists_local_graph_flow hd ho hu isCompact_singleton hm
  obtain ⟨t, ht, htR⟩ := exists_between hR
  have hxW := singleton_subset_iff.mp hsub
  have hti : t ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans ht, htR⟩
  let F := fun v => (Ψ t (x, v)).1
  have hc : ContDiffAt ℝ 1 F 0 := by
    have hi : ContDiffAt ℝ 1 (fun v : E => (t, x, v)) 0 :=
      contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
    exact ((hF.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hti, hxW⟩)).comp 0 hi).fst
  have hflow : ∀ᶠ v in 𝓝 (0 : E), ∃ z : ℝ → E × E, z 0 = (x, v) ∧ (z t).1 = F v ∧
      IsIntegralCurveOn z (fun _ => graphSpray u) (Icc (-R) R) ∧
      ∀ s ∈ Icc (-R) R, (z s).1 ∈ U := by
    have hmem : ∀ᶠ v in 𝓝 (0 : E), (x, v) ∈ W :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hW.eventually_mem hxW)
    filter_upwards [hmem] with v hv
    exact ⟨_, h0 _ hv, rfl, hz _ hv, fun _ hs => hBU (hB _ hv hs)⟩
  obtain ⟨G, hG⟩ := graph_endpoint_left_inverse ht hc (graph_endpoint_radial hd ho hu ht htR hflow)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hflow.and hG)
  refine ⟨ε * t, mul_pos hε ht, ?_⟩
  intro T y z w hT hδ hz hw
  have hpos := div_pos hT ht
  have hI : Icc 0 t ⊆ Icc (-R) R := Icc_subset_Icc (neg_nonpos.mpr hR.le) htR.le
  have hmap : MapsTo (fun s => s * (T / t)) (Icc 0 t) (Icc 0 T) := fun _ hs =>
    ⟨mul_nonneg hs.1 hpos.le,
      (mul_le_mul_of_nonneg_right hs.2 hpos.le).trans_eq (mul_div_cancel₀ T ht.ne')⟩
  have hrecover (c : ℝ → E × E) (h : IsUnitGraphRay u U x y T c) :
      (T / t) • (c 0).2 = G y := by
    obtain ⟨hx0, hy, hcurve, hcU, hunit⟩ := h
    have hnorm : ‖(c 0).2‖ ≤ 1 := by
      have h1 := hunit 0 (left_mem_Icc.mpr hT.le)
      rw [graphMetric, real_inner_self_eq_norm_sq] at h1
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp
        ((le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq h1)
    have hsmall : (T / t) • (c 0).2 ∈ ball (0 : E) ε := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
      exact (mul_le_of_le_one_right hpos.le hnorm).trans_lt ((div_lt_iff₀ ht).mpr hδ)
    obtain ⟨⟨d, hd0, hdF, hdcurve, hdU⟩, hleft⟩ := hball _ hsmall
    have he := graph_endpoint_rescale hd ho hu ht hcurve hcU hmap (hdcurve.mono hI)
      (fun s hs => hdU s (hI hs)) (by rw [hd0, hx0])
    rw [mul_div_cancel₀ T ht.ne', hy, hdF] at he
    rw [← he, hleft]
  refine eqOn_graph_integralCurve hd ho hu (convex_Icc 0 T) hz.2.2.1 hw.2.2.1
    hz.2.2.2.1 hw.2.2.2.1 (left_mem_Icc.mpr hT.le) (Prod.ext (hz.1.trans hw.1.symm) ?_)
  exact (smul_right_inj hpos.ne').mp ((hrecover z hz).trans (hrecover w hw).symm)

end RemovableSingularityLean.LocalGeometry
