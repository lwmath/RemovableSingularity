/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthHardPoint
import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# The Hardy inequality for ambient tests

§3. Integrate the position-field estimate on a compactly
contained open neighborhood of the support. No stability is needed.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1

open OneSidedCurvature

theorem growth_hard_smooth {F : E3 → E3 → ℝ} {S U : Set E3} {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (x,z))
    (hD : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fun y => F y n) x‖ ≤ L ∧ ‖fderiv ℝ (F x) n‖ ≤ L)
    (hs : embedded_surface S) (hp : proper_in S U) (hstat : stationary F S U)
    (ho : IsOpen U) (hu : U ⊆ B) (hr : U ⊆ closedBall (0:E3) (l / L))
    (v : E3 → ℝ) (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v) (ht : tsupport v ⊆ U) :
    (∫ x in S, v x ^ 2 ∂μ) ≤
      16 * L ^ 2 / l ^ 2 * (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S v x‖ ^ 2 ∂μ) := by
  obtain ⟨W,hW,hvw,hsub,hc⟩ := exists_open_between_and_isCompact_closure hk.isCompact ho ht
  obtain ⟨ν,hν,hn,hn'⟩ := exists_measurable_unit_normal hs
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  let X := (fun x => v x ^ 2) • (id : E3 → E3)
  have hX : ContDiff ℝ 1 X := (hv.pow 2).smul contDiff_id
  have hxt : tsupport X ⊆ W := by
    refine Subset.trans (closure_mono ?_) hvw
    intro x hx h
    exact hx (by simp [X,h])
  obtain ⟨hi,hz⟩ := higher_window_firstVariation hl hb' hh hf hs hstat hu hν hn' hW hc hsub hX hxt
  obtain ⟨hm,hμ⟩ := higher_window_measure hl hb' hstat hu hW hc hsub
  have hzero (x) (hx : x ∈ S) (h : x ∉ tsupport v) : v x = 0 ∧ gapBaseGradient S v x = 0 := by
    obtain ⟨f,hf'⟩ := hs x hx
    refine ⟨image_eq_zero_of_notMem_tsupport h,?_⟩
    rw [higher_gradient_local hs hx hf' (hv.differentiable one_ne_zero x)]
    simp [gradient,fderiv_of_notMem_tsupport ℝ h]
  have hi' {g : E3 → ℝ} (hg : ContinuousOn g (S ∩ W))
      (hs' : ∀ x ∈ S, x ∉ tsupport v → g x = 0) : IntegrableOn g (S ∩ W) μ :=
    sv_integrable hm hμ hg (hp.isCompact_inter hk ht) (inter_subset_inter_right S hvw)
      (fun x hx hne => ⟨hx.1,Classical.byContradiction fun h => hne (hs' x hx.1 h)⟩)
  have h₁ : IntegrableOn (fun x => v x ^ 2) (S ∩ W) μ :=
    hi' (hv.continuous.continuousOn.pow 2) (fun x hx h => by simp [(hzero x hx h).1])
  have h₂ : IntegrableOn (fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S v x‖ ^ 2) (S ∩ W) μ :=
    hi' ((continuous_norm.continuousOn.pow 2).mul
      (((higher_gradient_continuous hs hv).mono inter_subset_left).norm.pow 2))
      (fun x hx h => by simp [(hzero x hx h).2])
  have H := integral_mono_ae (h₁.const_mul (l ^ 2))
    ((hi.const_mul (2 * l)).add (h₂.const_mul (16 * L ^ 2))) (by
      filter_upwards [ae_restrict_mem hm] with x hx
      have hxB := hu (hp.1 hx.1)
      have hd : DifferentiableAt ℝ (F x) (ν x) :=
        ((hf x hxB (ν x) (norm_ne_zero_iff.mp ((hn x).trans_ne one_ne_zero))).differentiableAt
          (by decide)).comp (ν x) ((differentiableAt_const (c := x)).prodMk differentiableAt_id)
      obtain ⟨h₃,h₄⟩ := hD x hxB _ (hn x)
      exact growth_hard_point hs hx.1 (hn' x hx.1) hl hL
        (mem_closedBall_zero_iff.mp (hr (hp.1 hx.1))) (hb x hxB _ (hn x)) (hh x hxB)
        hd h₃ h₄ (hv.differentiable one_ne_zero x))
  rw [integral_add' (hi.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hz,mul_zero,zero_add] at H
  have hss : S ∩ W ⊆ S := inter_subset_left
  have hz' (x) (hx : x ∈ S \ (S ∩ W)) :=
    hzero x hx.1 (fun h => hx.2 ⟨hx.1,hvw h⟩)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hss
      (fun x hx => by simp [(hz' x hx).1]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hss
      (fun x hx => by simp [(hz' x hx).2]),div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact H

end RemovableSingularityLean.RemovalCriteria
