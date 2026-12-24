/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous approximation of a flux and its weak divergence

§4. Use the same normalized kernel for both components and the
continuous negative divergence. In the interior, translated kernels
are admissible weak tests, so convolution commutes with the divergence.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter Metric
open scoped Convolution ContDiff Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ
local notation "L" => ContinuousLinearMap.lsmul ℝ ℝ

variable {x : Plane} {s r R : ℝ} {z : Fin 2 → Plane → ℝ} {f g : Plane → ℝ}

private theorem tube_div_truncate (hf : ContinuousOn f (K s)) :
    Integrable ((B s).indicator f) :=
  ((hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall).integrable_indicator measurableSet_ball

private theorem tube_div_uniform {b : ℕ → ContDiffBump (0 : Plane)}
    (hrs : r < s) (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (hbs : ∀ n x, x ∈ K r → (b n).rOut + dist x 0 < s)
    (hfc : ContinuousOn f (K s)) :
    TendstoUniformlyOn (fun n => (b n).normed volume ⋆ (B s).indicator f) f atTop (K r) := by
  let F := (B s).indicator f
  have hF : Integrable F := tube_div_truncate hfc
  have hc := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hfc
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨a, ha, hdist⟩ := Metric.uniformContinuousOn_iff.mp hc _ (half_pos hε)
  filter_upwards [hb.eventually (gt_mem_nhds ha)] with n hn x hx
  have hx' := closedBall_subset_ball hrs hx
  have he : F x = f x := indicator_of_mem hx' _
  rw [← he, dist_comm]
  refine ((b n).dist_normed_convolution_le hF.aestronglyMeasurable ?_).trans_lt (half_lt_self hε)
  intro y hy
  have hy' := closedBall_subset_ball' (hbs n x hx) (ball_subset_closedBall hy)
  rw [he, show F y = f y from indicator_of_mem hy' _]
  exact (hdist y (ball_subset_closedBall hy') x (ball_subset_closedBall hx')
    ((mem_ball.mp hy).trans hn)).le

private theorem tube_div_identity (b : ContDiffBump (0 : Plane))
    (hx : b.rOut + dist x 0 < s) (hs : s < R) (hz : ∀ i, ContinuousOn (z i) (K s))
    (h : ∀ u : Plane → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ B R →
      (∫ y in B R, ∑ i, D u y (e i) * z i y) = ∫ y in B R, u y * g y) :
    -(∑ i, D (b.normed volume ⋆ (B s).indicator (z i)) x (e i)) =
      (b.normed volume ⋆ (B s).indicator g) x := by
  let k := b.normed volume
  let ψ := fun y => k (x - y)
  obtain ⟨hc, hcp, ht, hd⟩ := higher_moll_test b hx
  change tsupport ψ ⊆ B s at ht
  have hsub : B s ⊆ B R := ball_subset_ball hs.le
  have he := h ψ hc hcp (ht.trans hsub)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun y hy => by
        simp only [fderiv_of_notMem_tsupport ℝ (mt (@ht y) hy.2), zero_apply, zero_mul,
          Finset.sum_const_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (mt (@ht y) hy.2), zero_mul])] at he
  have hi (i) : IntegrableOn (fun y => D ψ y (e i) * z i y) (B s) := by
    have hu : Continuous (fun y => D ψ y (e i)) :=
      (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hu.continuousOn.mul (hz i)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hk : ContDiff ℝ 1 k := b.contDiff_normed
  have hK : HasCompactSupport k := b.hasCompactSupport_normed
  have hD (i) : -D (b.normed volume ⋆ (B s).indicator (z i)) x (e i) =
      ∫ y in B s, D ψ y (e i) * z i y := by
    have hF := (tube_div_truncate (hz i)).locallyIntegrable
    have hI := (hK.fderiv ℝ).convolutionExists_left ((L).precompL Plane)
      (hk.continuous_fderiv one_ne_zero) hF x
    rw [(hK.hasFDerivAt_convolution_left (L) hk hF x).fderiv,
      convolution_eq_swap, ContinuousLinearMap.integral_apply hI.integrable_swap,
      ← integral_neg, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change -(D k (x - y) (e i) * (B s).indicator (z i) y) =
      (B s).indicator (fun y => D ψ y (e i) * z i y) y
    by_cases hy : y ∈ B s
    · rw [indicator_of_mem hy, indicator_of_mem hy, hd y, neg_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, neg_zero]
  rw [← Finset.sum_neg_distrib]
  simp_rw [hD]
  rw [← integral_finsetSum _ (fun i _ => hi i), he, convolution_lsmul_swap,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (B s).indicator (fun y => ψ y * g y) y = ψ y * (B s).indicator g y
  by_cases hy : y ∈ B s
  · rw [indicator_of_mem hy, indicator_of_mem hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

/-- On each smaller closed disk, a continuous flux and its continuous
weak negative divergence are uniform limits of smooth fluxes and
their classical negative divergences. -/
theorem tube_div_moll (hr : 0 < r) (hrR : r < R)
    (hz : ∀ i, ContinuousOn (z i) (B R)) (hg : ContinuousOn g (B R))
    (h : ∀ u : Plane → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ B R →
      (∫ y in B R, ∑ i, D u y (e i) * z i y) = ∫ y in B R, u y * g y) :
    ∃ Z : ℕ → Fin 2 → Plane → ℝ, (∀ n i, ContDiff ℝ 1 (Z n i)) ∧
      (∀ i, TendstoUniformlyOn (fun n => Z n i) (z i) atTop (K r)) ∧
      TendstoUniformlyOn (fun n y => -(∑ i, D (Z n i) y (e i))) g atTop (K r) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hz' (i) := (hz i).mono (closedBall_subset_ball hsR)
  have hg' := hg.mono (closedBall_subset_ball hsR)
  let δ := min r ((s - r) / 2)
  have hδ : 0 < δ := lt_min hr (half_pos (sub_pos.mpr hrs))
  let t := fun n : ℕ => min δ (1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : 0 < t n := lt_min hδ (by positivity)
  let b := fun n : ℕ => (⟨t n / 2, t n, half_pos (ht n), half_lt_self (ht n)⟩ :
    ContDiffBump (0 : Plane))
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    simpa only [min_eq_right hδ.le] using (tendsto_const_nhds (x := δ)).min
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbs (n) (x) (hx : x ∈ K r) : (b n).rOut + dist x 0 < s := by
    have h : (b n).rOut ≤ (s - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h, mem_closedBall.mp hx, hrs]
  let Z := fun n i => (b n).normed volume ⋆ (B s).indicator (z i)
  refine ⟨Z, ?_, fun i => tube_div_uniform hrs hb hbs (hz' i), ?_⟩
  · intro n i
    exact (b n).hasCompactSupport_normed.contDiff_convolution_left (L)
      (b n).contDiff_normed (tube_div_truncate (hz' i)).locallyIntegrable
  refine (tube_div_uniform hrs hb hbs hg').congr (Eventually.of_forall fun n x hx => ?_)
  exact (tube_div_identity (b n) (hbs n x hx) hsR hz' h).symm

end RemovableSingularityLean.OneSidedCurvature
