/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLowStep
public import RemovableSingularityLean.OneSidedCurvature.TubeLowLip
import RemovableSingularityLean.OneSidedCurvature.TubeLowWeak
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Removing the height truncation

§4. On the active set, the regularized slope converges to
one and is bounded by one. The compact support of the smooth cutoff
controls both integrals. Approximate a Lipschitz cutoff only afterwards.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem tube_low_limit {S A U : Set E3} {ζ h f d : E3 → ℝ} {W : E3 → E3}
    {c C s : ℝ} {q r : ℕ → ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hh : ∀ x ∈ U, ContDiffAt ℝ 1 h x)
    (hf : ContinuousOn f S) (hf' : ∀ x ∈ S, f x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ n, ContDiff ℝ 1 (q n) ∧ Continuous (r n) ∧ ∀ t, HasDerivAt (q n) (-r n t) t)
    (hoff : ∀ n, ∀ x ∈ S, x ∉ A → q n (h x) = 0 ∧ r n (h x) = 0)
    (hon : ∀ x ∈ A, Tendsto (fun n => r n (h x)) atTop (𝓝 1) ∧
      ∀ n, 0 ≤ r n (h x) ∧ r n (h x) ≤ 1 ∧ |q n (h x)| ≤ s * r n (h x))
    (hc : 0 < c) (hC : 0 < C) (hsp : 0 ≤ s)
    (hb : ∀ x ∈ A, |d x| ≤ C * (f x + s) ∧ c * f x ^ 2 ≤ fderiv ℝ h x (W x) ∧
      ∀ v : E3 → ℝ, DifferentiableAt ℝ v x →
        |fderiv ℝ v x (W x)| ≤ C * f x * ‖gapBaseGradient S v x‖)
    (hw : ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      IntegrableOn (fun x => φ x * d x + fderiv ℝ φ x (W x)) S μ ∧
      (∫ x in S, φ x * d x + fderiv ℝ φ x (W x) ∂μ) = 0)
    (hl : ∃ B, LipschitzOnWith B ζ S) (hk : HasCompactSupport (S.domRestrict ζ)) :
    (∫ x in A, ζ x ^ 2 * f x ^ 2 ∂μ) ≤
      (C + 4 * C ^ 2 / c) / (c/2) * s ^ 2 *
        ∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ := by
  have hfin : ∀ K ⊆ S, IsCompact K → μ K < ⊤ := by
    intro K hK hck
    refine finite_area_of_compact_c1 ?_ hck hK
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  have hfb (x) (hx : x ∈ S) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (hf' x hx).1]
    exact (hf' x hx).2
  refine tube_low_lip hs ho hp.1 hA ha hfin hf hfb ?_ hl hk
  intro v hv hkv htv
  have hi {u : E3 → ℝ} (hu : ContinuousOn u S) (hz : ∀ x ∉ tsupport v, u x = 0) :
      IntegrableOn u A μ := by
    have hu' : tsupport u ⊆ tsupport v :=
      closure_minimal (fun x hx => Classical.byContradiction fun h => hx (hz x h)) (isClosed_tsupport _)
    exact (tube_low_integrable hs ho hp.1 hfin hp hu
      (hkv.isCompact.of_isClosed_subset (isClosed_tsupport _) hu') (hu'.trans htv)).mono_set ha
  have hv₂ : ContinuousOn (fun y => v y ^ 2) S := hv.continuous.continuousOn.pow 2
  let L := fun x => v x ^ 2 * f x ^ 2
  have hL : ContinuousOn L S := hv₂.mul (hf.pow 2)
  have hLz (x) (hx : x ∉ tsupport v) : L x = 0 := by
    simp [L,image_eq_zero_of_notMem_tsupport hx]
  have hR : IntegrableOn (fun x => v x ^ 2 + ‖gapBaseGradient S v x‖ ^ 2) A μ := by
    refine hi (hv₂.add ((higher_gradient_continuous hs hv).norm.pow 2)) ?_
    intro x hx
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    simp [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_nhds,
      image_eq_zero_of_notMem_tsupport hx]
  have hI n : IntegrableOn (fun x => r n (h x) * L x) A μ := by
    have ht : ContinuousOn h S := fun x hx => (hh x (hp.1 hx)).continuousAt.continuousWithinAt
    refine hi (((hq n).2.1.comp_continuousOn ht).mul hL) ?_
    exact fun x hx => by simp [hLz x hx]
  have hlim : Tendsto (fun n => ∫ x in A, r n (h x) * L x ∂μ) atTop (𝓝 (∫ x in A, L x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence L (fun n => (hI n).aestronglyMeasurable)
      (hi hL hLz) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hA] with x hx
      have hp' : 0 ≤ L x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      obtain ⟨h₁,h₂,_⟩ := (hon x hx).2 n
      rw [Real.norm_of_nonneg (mul_nonneg h₁ hp')]
      exact mul_le_of_le_one_left hp' h₂
    filter_upwards [ae_restrict_mem hA] with x hx
    simpa only [one_mul] using ((hon x hx).1.mul_const (L x))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < c / 2)]
  refine le_of_tendsto ((hlim.const_mul (c / 2))) (Eventually.of_forall fun n => ?_)
  refine tube_low_step (measurableSet_gap_surface hs) hA ha hp.1 hh hv hkv htv
    (hq n).1 (hq n).2.2 (hoff n) (fun x hx => (hon x hx).2 n) hc hC hsp ?_ hw (hI n) hR
  intro x hx
  obtain ⟨hd,hco,hv'⟩ := hb x hx
  exact ⟨(hf' x (ha hx)).1,hd,hv' v (hv.differentiable one_ne_zero x),hco⟩

end RemovableSingularityLean.OneSidedCurvature
