/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.ODE.Basic
import RemovableSingularityLean.LocalGeometry.FlowExistence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compactness for segments of a continuous vector field

§2 of `p:flow`. Reparametrize each segment to the unit interval. The
duration then multiplies the field, so limits exist even when durations tend
to zero. No uniqueness or differentiability of the field is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter BoundedContinuousFunction
open scoped Topology

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {V : Z → Z} {S : Set Z} {R : ℝ}

private theorem exists_subseq_scaled_curve (hS : IsCompact S) (hV : ContinuousOn V S)
    (hR : 0 < R) {T : ℕ → ℝ} {Y : ℕ → ℝ → Z} (hT : ∀ n, T n ∈ Icc 0 R)
    (hy : ∀ n, IsIntegralCurveOn (Y n) (fun _ z => T n • V z) (Icc 0 1))
    (hm : ∀ n, MapsTo (Y n) (Icc 0 1) S) :
    ∃ r ∈ Icc 0 R, ∃ z : ℝ → Z,
      IsIntegralCurveOn z (fun _ w => r • V w) (Icc 0 1) ∧ MapsTo z (Icc 0 1) S ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (T ∘ φ) atTop (𝓝 r) ∧
        TendstoUniformlyOn (Y ∘ φ) z atTop (Icc 0 1) := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hV
  let I := Icc (0 : ℝ) 1
  let F : ℕ → I →ᵇ Z := fun n => mkOfCompact ⟨I.domRestrict (Y n), (hy n).continuousOn.domRestrict⟩
  have hc : IsCompact (closure (range F)) := by
    refine arzela_ascoli S hS _ ?_ ?_
    · rintro _ t ⟨n, rfl⟩
      exact hm n t.property
    refine Metric.equicontinuous_of_continuity_modulus (fun d => R * C * d)
      (by simpa only [mul_zero, id_eq] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (R * C)) _ ?_
    rintro t s ⟨_, n, rfl⟩
    change dist (Y n t) (Y n s) ≤ R * C * dist (t : ℝ) (s : ℝ)
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hy n) ?_ s.property t.property
    intro a ha
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hT n).1]
    exact mul_le_mul (hT n).2 (hC _ (hm n ha)) (norm_nonneg _) hR.le
  obtain ⟨⟨r, g⟩, ⟨hr, _⟩, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod hc).tendsto_subseq (x := fun n => (T n, F n))
      (fun n => ⟨hT n, subset_closure (mem_range_self n)⟩)
  have ht : Tendsto (T ∘ φ) atTop (𝓝 r) := hlim.fst_nhds
  have hg : Tendsto (F ∘ φ) atTop (𝓝 g) := hlim.snd_nhds
  let z : ℝ → Z := fun t => if h : t ∈ I then g ⟨t, h⟩ else 0
  have hz : I.domRestrict z = ⇑g := by
    ext t
    exact dite_eq_left t.property
  have hu : TendstoUniformlyOn (Y ∘ φ) z atTop I := by
    rw [tendstoUniformlyOn_iff_restrict, hz]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg
  have hv : TendstoUniformlyOn (fun n w => T (φ n) • V w) (fun w => r • V w) atTop S := by
    have hl : Tendsto (fun n => ‖r - T (φ n)‖ * C) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_mul] using
        (tendsto_const_nhds (x := r) |>.sub ht).norm.mul_const C
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn w hw
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg _)).trans_lt hn
  refine ⟨r, hr, z, integralCurveOn_of_uniform_limit zero_lt_one hS
    (continuousOn_const.smul hV) hv (fun n => hy (φ n)) (fun n => hm (φ n)) hu, ?_,
    φ, hφ, ht, hu⟩
  exact fun t ht => hS.isClosed.mem_of_tendsto (hu.tendsto_at ht)
    (.of_forall fun n => hm (φ n) ht)

private theorem scaled_curve_iff {r : ℝ} (hr : 0 ≤ r) {a b : Z} :
    (∃ z : ℝ → Z, z 0 = a ∧ z r = b ∧
      IsIntegralCurveOn z (fun _ => V) (Icc 0 r) ∧ MapsTo z (Icc 0 r) S) ↔
    (∃ z : ℝ → Z, z 0 = a ∧ z 1 = b ∧
      IsIntegralCurveOn z (fun _ w => r • V w) (Icc 0 1) ∧ MapsTo z (Icc 0 1) S) := by
  constructor
  · rintro ⟨z, ha, hb, hz, hm⟩
    have hs : MapsTo (fun t => r * t) (Icc 0 1) (Icc 0 r) :=
      fun _ ht => ⟨mul_nonneg hr ht.1, mul_le_of_le_one_right hr ht.2⟩
    refine ⟨z ∘ (fun t => r * t), by simpa only [Function.comp_apply, mul_zero] using ha,
      by simpa only [Function.comp_apply, mul_one] using hb, ?_, hm.comp hs⟩
    intro t ht
    have hd : HasDerivAt (fun s => r * s) r t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul r
    exact (hz _ (hs ht)).scomp t hd.hasDerivWithinAt hs
  rintro ⟨z, ha, hb, hz, hm⟩
  rcases hr.eq_or_lt with rfl | hr
  · have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hz (C := 0) (by intro t _; simp only [zero_smul, norm_zero, le_refl])
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [zero_mul] at h
    have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    refine ⟨z, ha, he.symm.trans hb, ?_, hm.mono_left (Icc_subset_Icc_right zero_le_one)⟩
    intro t _
    rw [Icc_self, hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.singleton
  have hs : MapsTo (fun t => r⁻¹ * t) (Icc 0 r) (Icc 0 1) := by
    intro t ht
    exact ⟨mul_nonneg (inv_nonneg.mpr hr.le) ht.1,
      (mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')⟩
  refine ⟨z ∘ (fun t => r⁻¹ * t), by simpa only [Function.comp_apply, mul_zero] using ha,
    by simpa only [Function.comp_apply, inv_mul_cancel₀ hr.ne'] using hb, ?_, hm.comp hs⟩
  intro t ht
  have hd : HasDerivAt (fun s => r⁻¹ * s) r⁻¹ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul r⁻¹
  simpa only [Function.comp_apply, inv_smul_smul₀ hr.ne'] using
    (hz _ (hs ht)).scomp t hd.hasDerivWithinAt hs

/-- All durations and endpoint pairs of solutions staying in a fixed compact
set form a compact set. Both endpoints are included in the differential equation. -/
theorem isCompact_integralCurve_ends (hS : IsCompact S) (hV : ContinuousOn V S) (hR : 0 < R) :
    IsCompact {p : ℝ × Z × Z | p.1 ∈ Icc 0 R ∧
      ∃ z : ℝ → Z, z 0 = p.2.1 ∧ z p.1 = p.2.2 ∧
        IsIntegralCurveOn z (fun _ => V) (Icc 0 p.1) ∧ MapsTo z (Icc 0 p.1) S} := by
  refine isCompact_iff_isSeqCompact.mpr ?_
  intro p hp
  have ht (n : ℕ) : (p n).1 ∈ Icc 0 R := (hp n).1
  choose Y ha hb hy hm using fun n => (scaled_curve_iff (ht n).1).mp (hp n).2
  obtain ⟨r, hr, z, hz, hs, φ, hφ, hlim, hu⟩ := exists_subseq_scaled_curve hS hV hR ht hy hm
  refine ⟨(r, z 0, z 1), ⟨hr, (scaled_curve_iff hr.1).mpr ⟨z, rfl, rfl, hz, hs⟩⟩,
    φ, hφ, ?_⟩
  have h := hlim.prodMk_nhds ((hu.tendsto_at (left_mem_Icc.mpr zero_le_one)).prodMk_nhds
    (hu.tendsto_at (right_mem_Icc.mpr zero_le_one)))
  exact h.congr' (.of_forall fun n => by simp only [Function.comp_apply, ha, hb])

end RemovableSingularityLean.LocalGeometry
