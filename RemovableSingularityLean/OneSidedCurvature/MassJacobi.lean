/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Growth and level crossing for the polar Jacobi factor

§4. Comparing the derivative to its preceding maximum bounds
its possible drop using only an upper curvature bound. This yields a linear
lower bound from the origin and another one from the last crossing of a
quarter of the maximum.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry

variable {K j d : ℝ → ℝ} {C T : ℝ} (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ s ∈ Icc 0 T, HasDerivAt j (d s) s)
    (hd' : ∀ s ∈ Icc 0 T, HasDerivAt d (-K s * j s) s)
    (hC : 0 ≤ C) (hK : ∀ s ∈ Icc 0 T, K s ≤ C) (hsmall : C * T ^ 2 ≤ 1 / 8)

include hj hd hj' hd' hC hK hsmall

private theorem mass_jacobi_drop {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s ≤ T) :
    d u / 2 ≤ d s := by
  have hs₀ := hu.trans hus
  have hT := hs₀.trans hs
  have hc : ContinuousOn d (Icc 0 s) := fun x hx =>
    (hd' x (Icc_subset_Icc_right hs hx)).continuousAt.continuousWithinAt
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀⟩ hc
  have hdb : 1 ≤ d b := hd ▸ hmax (left_mem_Icc.mpr hs₀)
  have hdu : d u ≤ d b := hmax ⟨hu, hus⟩
  rcases hb.2.eq_or_lt with he | hbs
  · rw [← he]
    linarith only [hdb, hdu]
  obtain ⟨x, hx, y, hy, he⟩ := exists_polar_jacobi_deriv_sub hj hj' hd' hb.1 hbs hs
  have hx₀ := hb.1.trans hx.1.le
  have hxT := hx.2.le.trans hs
  have hys := hy.2.le.trans hx.2.le
  have hyT := hys.trans hs
  have hdy : 0 < d y := polar_jacobi_deriv_pos hj hd hj' hd' hC hK ⟨hy.1.le, hyT⟩
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hyT 2) hC).trans_lt
      (hsmall.trans_lt (by norm_num)))
  have hp : x * (s - b) ≤ T ^ 2 := by
    rw [sq]
    exact mul_le_mul hxT ((sub_le_self s hb.1).trans hs) (sub_nonneg.mpr hbs.le) hT
  have hcoef := (mul_le_mul (hK x ⟨hx₀, hxT⟩) hp
    (mul_nonneg hx₀ (sub_nonneg.mpr hbs.le)) hC).trans hsmall
  have hdrop : d b - d s ≤ 1 / 8 * d b := by
    rw [he]
    exact mul_le_mul hcoef (hmax ⟨hy.1.le, hys⟩) hdy.le (by norm_num)
  linarith only [hdu, hdb, hdrop]

private theorem mass_jacobi_growth {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ T) :
    d a / 2 * (s - a) ≤ j s - j a := by
  rcases has.eq_or_lt with he | hlt
  · rw [he, sub_self, sub_self, mul_zero]
  have h (x : ℝ) (hx : x ∈ Icc a s) := hj' x (Icc_subset_Icc ha hs hx)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope j d hlt
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp
    ((mass_jacobi_drop hj hd hj' hd' hC hK hsmall ha hx.1.le (hx.2.le.trans hs)).trans_eq he)

/-- The normalized Jacobi solution grows at least linearly up to the endpoint. -/
theorem mass_jacobi_lower : ∀ s ∈ Icc 0 T, s / 2 ≤ j s := by
  intro s hs
  have h := mass_jacobi_growth hj hd hj' hd' hC hK hsmall le_rfl hs.1 hs.2
  rw [hd, hj, sub_zero, sub_zero] at h
  linarith only [h]

/-- If the angular factor exceeds four times the radius, take the last
quarter-level crossing before a maximum of its derivative. Both the
derivative and the factor then admit lower bounds up to the given radius. -/
theorem mass_jacobi_crossing {r : ℝ} (hr : r ∈ Ioc 0 T) (hjr : 4 * r < j r) :
    ∃ L a b : ℝ, 4 < L ∧ 0 < a ∧ a < b ∧ b ≤ r ∧ d b = L ∧ d a = L / 4 ∧
      (∀ s ∈ Icc 0 r, j s ≤ L * s) ∧
      (∀ s ∈ Icc a r, L / 8 ≤ d s ∧ L * (s - a) / 8 ≤ j s) := by
  have hc : ContinuousOn d (Icc 0 r) := fun x hx =>
    (hd' x (Icc_subset_Icc_right hr.2 hx)).continuousAt.continuousWithinAt
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hr.1.le⟩ hc
  have hub (s : ℝ) (hs : s ∈ Icc 0 r) : j s ≤ d b * s := by
    rcases hs.1.eq_or_lt with he | hpos
    · rw [← he, hj, mul_zero]
    obtain ⟨y, hy, he⟩ := exists_polar_jacobi_slope hj hj' ⟨hpos, hs.2.trans hr.2⟩
    rw [(div_eq_iff hpos.ne').mp he]
    exact mul_le_mul_of_nonneg_right (hmax ⟨hy.1.le, hy.2.le.trans hs.2⟩) hpos.le
  have hL : 4 < d b := lt_of_mul_lt_mul_right
    (hjr.trans_le (hub r (right_mem_Icc.mpr hr.1.le))) hr.1.le
  have hlevel : d b / 4 ∈ Ioo (d 0) (d b) := by
    rw [hd]
    constructor <;> linarith only [hL]
  have hcb := hc.mono (Icc_subset_Icc_right hb.2)
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo hb.1 hcb hlevel
  have hk : IsCompact (Icc 0 b ∩ d ⁻¹' {d b / 4}) :=
    isCompact_Icc.of_isClosed_subset
      (hcb.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ha⟩ := hk.exists_isGreatest ⟨u, Ioo_subset_Icc_self hu, he⟩
  have ha₀ : 0 < a := hu.1.trans_le (ha.2 ⟨Ioo_subset_Icc_self hu, he⟩)
  have hda : d a = d b / 4 := ha.1.2
  have hab : a < b := ha.1.1.2.lt_of_ne (ne_of_apply_ne d (hda.trans_lt hlevel.2).ne)
  refine ⟨d b, a, b, hL, ha₀, hab, hb.2, rfl, hda, hub, ?_⟩
  intro s hs
  have hsT := hs.2.trans hr.2
  have hd₁ := mass_jacobi_drop hj hd hj' hd' hC hK hsmall ha₀.le hs.1 hsT
  have hg := mass_jacobi_growth hj hd hj' hd' hC hK hsmall ha₀.le hs.1 hsT
  have hj₁ := mass_jacobi_lower hj hd hj' hd' hC hK hsmall a ⟨ha₀.le, hs.1.trans hsT⟩
  rw [hda] at hd₁ hg
  exact ⟨by linarith only [hd₁], by linarith only [hg, hj₁, ha₀]⟩

end RemovableSingularityLean.OneSidedCurvature
