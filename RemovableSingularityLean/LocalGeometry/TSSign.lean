/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Comparing sides of local regular equations

§2. A common positive transverse direction orders both equations
on short parallel segments. Their unique zeros coincide and the sign
comparison therefore holds throughout a neighborhood of the point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

local notation "D" => fderiv ℝ
variable {S : Set E3} {x v : E3} {f g : E3 → ℝ}

private theorem ts_linear_pos (hf : defines_surface_at 2 f S x) :
    0 < D f x (gapLocalNormal f x) := by
  have hn := (gap_local_normal_eventually hf).self_of_nhds.2.1
  have hp := norm_pos_iff.mpr (NormedSpace.norm_normalize_eq_one_iff.mp hn)
  rw [← inner_gradient_left, gapLocalNormal, NormedSpace.normalize, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_pos (inv_pos.mpr hp) (pow_pos hp _)

private theorem ts_linear_near (hf : ContDiffAt ℝ 2 f x) (h : 0 < D f x v) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ 0 < D f z v := by
  have hc : ContinuousAt (fun z => D f z v) x :=
    (hf.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply continuousAt_const
  filter_upwards [hf.eventually (by simp), hc.eventually (lt_mem_nhds h)] with z hz hp
  exact ⟨hz.differentiableAt (by decide), hp⟩

private theorem ts_line_mono {y : E3} {r : ℝ}
    (h : ∀ t ∈ Icc (-r) r, DifferentiableAt ℝ f (y + t • v) ∧ 0 < D f (y + t • v) v) :
    ContinuousOn (fun t : ℝ => f (y + t • v)) (Icc (-r) r) ∧
      StrictMonoOn (fun t : ℝ => f (y + t • v)) (Icc (-r) r) := by
  have hd (t) (ht : t ∈ Icc (-r) r) :
      HasDerivAt (fun s : ℝ => f (y + s • v)) (D f (y + t • v) v) t := by
    have hh := ((hasDerivAt_id' t).smul_const v).const_add y
    rw [one_smul] at hh
    exact (h t ht).1.hasFDerivAt.comp_hasDerivAt t hh
  have hc : ContinuousOn (fun t : ℝ => f (y + t • v)) (Icc (-r) r) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_⟩
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact (h t (interior_subset ht)).2

private theorem ts_compare (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hfx : f x = 0) (he : ∀ᶠ z in 𝓝 x, f z = 0 → g z = 0)
    (hvf : 0 < D f x v) (hvg : 0 < D g x v) :
    ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < g y := by
  let L : E3 × ℝ → E3 := fun p => p.1 + p.2 • v
  have hL : Continuous L := continuous_fst.add (continuous_snd.smul continuous_const)
  have htend : Tendsto L (𝓝 (x,0)) (𝓝 x) := by
    simpa [L] using hL.tendsto (x,0)
  have hh := htend.eventually ((ts_linear_near hf hvf).and ((ts_linear_near hg hvg).and he))
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨r, hr, hI⟩ := nhds_basis_closedBall.mem_iff.mp hV
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hI
  have h (y) (hy : y ∈ U) (t) (ht : t ∈ Icc (-r) r) :=
    hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,hI ht⟩)
  have hm (y) (hy : y ∈ U) :=
    ts_line_mono (y := y) (f := f) (v := v) (r := r) fun t ht => (h y hy t ht).1
  have hx := mem_of_mem_nhds hU
  have hr' : -r < 0 := neg_lt_zero.mpr hr
  have hle : -r ≤ r := (hr'.trans hr).le
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨hr'.le,hr.le⟩
  have hleft := (hm x hx).2 (left_mem_Icc.mpr hle) h0 hr'
  have hright := (hm x hx).2 h0 (right_mem_Icc.mpr hle) hr
  simp only [zero_smul, add_zero, hfx] at hleft hright
  have hc (t) (ht : t ∈ Icc (-r) r) :
      ContinuousAt (fun y => f (y + t • v)) x :=
    (h x hx t ht).1.1.continuousAt.comp (f := fun y => y + t • v)
      (continuousAt_id.add continuousAt_const)
  filter_upwards [hU, (hc (-r) (left_mem_Icc.mpr hle)).eventually (gt_mem_nhds hleft),
    (hc r (right_mem_Icc.mpr hle)).eventually (lt_mem_nhds hright)] with y hy hl hr''
  obtain ⟨hc', hm'⟩ := hm y hy
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hle hc'
    (show (0 : ℝ) ∈ Icc (f (y + -r • v)) (f (y + r • v)) from ⟨hl.le,hr''.le⟩)
  have hg' := (ts_line_mono (y := y) (f := g) (v := v) (r := r)
    fun s hs => (h y hy s hs).2.1).2
  have hz : g (y + t • v) = 0 := (h y hy t ht).2.2 ht'
  simpa only [zero_smul, add_zero, ht', hz] using
    (hm'.lt_iff_lt ht h0).trans (hg'.lt_iff_lt ht h0).symm

/-- Aligned unit gradients determine the same positive side. -/
theorem ts_same_side (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    (hg : defines_surface_at 2 g S x) (he : gapLocalNormal f x = gapLocalNormal g x) :
    ∀ᶠ y in 𝓝 x, 0 < f y ↔ 0 < g y := by
  apply ts_compare (contMDiffAt_iff_contDiffAt.mp hf.1) (contMDiffAt_iff_contDiffAt.mp hg.1)
    (hf.2.2.self_of_nhds.mp hx) _ (ts_linear_pos hf)
  · rw [he]
    exact ts_linear_pos hg
  · filter_upwards [hf.2.2, hg.2.2] with y hy hy' using fun h => hy'.mp (hy.mpr h)

/-- Opposite unit gradients interchange the two sides. -/
theorem ts_opp_side (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    (hg : defines_surface_at 2 g S x) (he : gapLocalNormal f x = -gapLocalNormal g x) :
    ∀ᶠ y in 𝓝 x, 0 < f y ↔ g y < 0 := by
  have hc : ContDiffAt ℝ 2 g x := contMDiffAt_iff_contDiffAt.mp hg.1
  have heq : ∀ᶠ z in 𝓝 x, f z = 0 → -g z = 0 := by
    filter_upwards [hf.2.2, hg.2.2] with y hy hy' h using neg_eq_zero.mpr (hy'.mp (hy.mpr h))
  have hd : 0 < D (fun z => -g z) x (gapLocalNormal f x) := by
    rw [he, fderiv_fun_neg, neg_apply, map_neg, neg_neg]
    exact ts_linear_pos hg
  simpa only [neg_pos] using ts_compare (g := fun z => -g z) (contMDiffAt_iff_contDiffAt.mp hf.1)
    hc.neg (hf.2.2.self_of_nhds.mp hx) heq (ts_linear_pos hf) hd

end RemovableSingularityLean.LocalGeometry
