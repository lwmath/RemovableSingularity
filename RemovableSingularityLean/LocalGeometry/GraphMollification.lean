/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity

/-!
# Smooth approximation of a C² graph

§2. Localize the graph height near a compact
set, then convolve with a shrinking smooth kernel. Differentiating on the height
side twice gives uniform convergence through order two without a third derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U K : Set E} {u : E → ℝ}

private theorem exists_graph_cutoff (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] u := by
  obtain ⟨δ, hδ, hδU⟩ := hk.exists_cthickening_subset_open ho hsub
  obtain ⟨χ, hχ, -, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have ht : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hs]
    exact closure_thickening_subset_cthickening δ K
  have hc : HasCompactSupport χ := hk.cthickening.of_isClosed_subset (isClosed_tsupport χ) ht
  refine ⟨χ * u, contDiff_iff_contDiffAt.mpr ?_, hc.mul_right, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hu.contDiffAt (ho.mem_nhds hx))
    · have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hδU (ht h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [Pi.mul_apply, hy, Pi.zero_apply, zero_mul]
  · intro x hx
    filter_upwards [nhds_le_nhdsSet hx (cthickening_mem_nhdsSet K (half_pos hδ))] with y hy
    simp only [Pi.mul_apply, (h1 y).mp hy, one_mul]

section Convolution

variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}

private theorem fderiv_graph_mollification (b : ContDiffBump (0 : E))
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    fderiv ℝ (b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] g) =
      (b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] fderiv ℝ g) := by
  funext x
  exact (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    b.integrable_normed.locallyIntegrable hg x).fderiv

private theorem tendsto_graph_mollification [CompleteSpace F] (hk : IsCompact K)
    {b : ℕ → ContDiffBump (0 : E)} (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (hg : Continuous g) :
    TendstoUniformlyOn (fun n => (b n).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] g)
      g atTop K := by
  have huc : UniformContinuousOn g (cthickening 1 K) :=
    hk.cthickening.uniformContinuousOn_of_continuous hg.continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc _ (half_pos hε)
  filter_upwards [hb.eventually (gt_mem_nhds (lt_min one_pos hδ))] with n hn x hx
  rw [dist_comm]
  refine ((b n).dist_normed_convolution_le hg.aestronglyMeasurable ?_).trans_lt (half_lt_self hε)
  intro y hy
  obtain ⟨hy₁, hyδ⟩ := lt_min_iff.mp ((mem_ball.mp hy).trans hn)
  exact (hdist y (mem_cthickening_of_dist_le y x _ K hx hy₁.le)
    x (self_subset_cthickening K hx) hyδ).le

end Convolution

/-- Smooth heights approximating a C² height and its first two derivatives uniformly
on any compact subset of its open domain. -/
theorem exists_graph_smooth_approximation (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) :
    ∃ f : ℕ → E → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ TendstoUniformlyOn f u atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) atTop K := by
  obtain ⟨g, hg, hc, heq⟩ := exists_graph_cutoff ho hk hsub hu
  borelize E
  let ν := (Measure.addHaar : Measure E)
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let b := fun n : ℕ => (⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩ :
    ContDiffBump (0 : E))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let f := fun n => (b n).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] g
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have hd (n : ℕ) : fderiv ℝ (f n) =
      (b n).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] fderiv ℝ g :=
    fderiv_graph_mollification ν (b n) (hg.of_le (by decide)) hc
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact fun n => (b n).hasCompactSupport_normed.contDiff_convolution_left _
      (b n).contDiff_normed hg.continuous.locallyIntegrable
  · exact (tendsto_graph_mollification ν hk hb hg.continuous).congr_right
      fun x hx => (heq x hx).eq_of_nhds
  · simp only [hd]
    exact (tendsto_graph_mollification ν hk hb hg'.continuous).congr_right
      fun x hx => (heq x hx).fderiv_eq
  · simp only [hd, fderiv_graph_mollification ν _ hg' (hc.fderiv ℝ)]
    exact (tendsto_graph_mollification ν hk hb (hg'.continuous_fderiv one_ne_zero)).congr_right
      fun x hx => (heq x hx).fderiv.fderiv_eq

end RemovableSingularityLean.LocalGeometry
