/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapBlocks
public import RemovableSingularityLean.LocalGeometry.LogGapScaling
public import RemovableSingularityLean.LocalGeometry.LogGapAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the averaged coefficients

§2, in the Euclidean chart convention of §2.
The bounds on the ambient integrand are uniform in position and unit
direction. A single smallness threshold works for every shape operator
and point with the prescribed interior margin.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace

variable {T W : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {i : T →ₗᵢ[ℝ] W} {D : T →L[ℝ] T} {a b c ε m L : ℝ} {x n : W}
  {G : W × W → ℝ}
  {U : Set W}

/-- Choose the threshold before the curvature, point and graph. -/
theorem exists_gap_threshold {ρ : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hL : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ ∧ ε ≤ 1 / 10 ∧ 16 * L * (5 * ε) ≤ m / 2 := by
  let ε := min ρ (min (1 / 10) (m / (160 * L)))
  have ht := (min_le_right ρ (min (1 / 10) (m / (160 * L))))
  refine ⟨ε, by unfold ε; positivity, min_le_left _ _, ht.trans (min_le_left _ _), ?_⟩
  have ha : ε ≤ m / (160 * L) := ht.trans (min_le_right _ _)
  linarith only [(le_div_iff₀ (by positivity : 0 < 160 * L)).mp ha]

private theorem gap_segment_point {p : ℝ × T}
    (hU : IsOpen U) (hmargin : closedBall x ε ⊆ U)
    (hhom : ∀ y ∈ U, ∀ r : W, ∀ t : ℝ, 0 < t → G (y, t • r) = t * G (y, r))
    (hreg : ∀ y ∈ U, ∀ r : W, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunit : ∀ y ∈ U, ∀ r : W, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ u : W, ⟪n, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, n) (0, u) (0, u))
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hD : ‖D‖ ≤ a) (hb : |b| ≤ 2 * a) (hc : |c| ≤ a ^ 2)
    (hm : 0 < m) (hL : 0 < L)
    (he : ε ≤ 1 / 10) (hs : 16 * L * (5 * ε) ≤ m / 2)
    (hz : 0 ≤ p.1) (hp : p.1 * (1 + a) + ‖p.2‖ ≤ ε) :
    let F := G ∘ gapJet x n i D b c
    let H := fderiv ℝ (fderiv ℝ F) p
    ContDiffAt ℝ 2 F p ∧
    (∀ v : T, m / 8 * ‖v‖ ^ 2 ≤ H (0, v) (0, v) ∧
      H (0, v) (0, v) ≤ 1024 * L * ‖v‖ ^ 2) ∧
    (∀ v : T, |H (1, 0) (0, v)| ≤ 1024 * L * (1 + a) * ‖v‖) ∧
    |H (1, 0) (1, 0)| ≤ 1024 * L * (1 + a ^ 2) := by
  have ha := (norm_nonneg _).trans hD
  have hza : p.1 * a ≤ ε := by linarith only [hp, hz, norm_nonneg p.2]
  have hξ : ‖p.2‖ ≤ ε := by linarith only [hp, hz, mul_nonneg hz ha]
  obtain ⟨hq, hZ⟩ := gap_area_bounds hn i hD hb hc hz hza hξ he
  let y := x + p.1 • n
  let q := (gapJet x n i D b c p).2
  have hy : y ∈ U := by
    apply hmargin
    rw [mem_closedBall, dist_eq_norm, show y - x = p.1 • n from add_sub_cancel_left _ _,
      norm_smul, hn, mul_one, Real.norm_of_nonneg hz]
    linarith only [hp, mul_nonneg hz ha, norm_nonneg p.2]
  have hnear : ‖q - n‖ ≤ 1 / 2 := hq.trans (by linarith only [he])
  have hcost : 16 * L * ‖q - n‖ ≤ m / 2 :=
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 16 * L)).trans hs
  obtain ⟨hl, hh⟩ := gap_norm_band hn hnear
  have hscale {r : W} := gap_derivative_bounds_of_homogeneous (q := r) hU hy hhom hreg
    (hunit y hy)
  obtain ⟨hF, hH, _⟩ := hscale hl hh
  have hdiff (r : W) (hr : 1 / 2 ≤ ‖r‖) : ContDiffAt ℝ 3 G (y, r) :=
    hreg y hy r (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr))
  have hG : ContDiffAt ℝ 2 G (gapJet x n i D b c p) := (hdiff q hl).of_le (by norm_num)
  have he' := gap_hessian_lower hn hnear hcost
    (fun r hr hr' => ⟨hdiff r hr, (hscale hr hr').2.2⟩) (hell y hy)
  exact ⟨hG.comp p (contDiff_gapJet x n i D b c).contDiffAt,
    gap_block_bounds hn hi hD hc hz (by linarith only [hza, he]) hZ hm hL hG hF hH he'⟩

/-- Uniform two-sided principal bound and both lower-order bounds for the
actual averaged Hessian of the normal graph density. The segment regularity
is returned too, to use in the weak equation with these same coefficients. -/
theorem gap_coefficient_bounds [FiniteDimensional ℝ T] {w : ℝ × T}
    (hU : IsOpen U) (hmargin : closedBall x ε ⊆ U)
    (hhom : ∀ y ∈ U, ∀ r : W, ∀ t : ℝ, 0 < t → G (y, t • r) = t * G (y, r))
    (hreg : ∀ y ∈ U, ∀ r : W, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunit : ∀ y ∈ U, ∀ r : W, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ u : W, ⟪n, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, n) (0, u) (0, u))
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hD : ‖D‖ ≤ a) (hb : |b| ≤ 2 * a) (hc : |c| ≤ a ^ 2)
    (hm : 0 < m) (hL : 0 < L)
    (he : ε ≤ 1 / 10) (hs : 16 * L * (5 * ε) ≤ m / 2)
    (hz : 0 ≤ w.1) (hw : w.1 * (1 + a) + ‖w.2‖ ≤ ε) :
    let F := G ∘ gapJet x n i D b c
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (t • w)) ∧
    (gapP F w).IsSymmetric ∧
    (∀ v : T, m / 8 * ‖v‖ ^ 2 ≤ ⟪gapP F w v, v⟫ ∧
      ⟪gapP F w v, v⟫ ≤ 1024 * L * ‖v‖ ^ 2) ∧
    ‖gapB F w‖ ≤ 1024 * L * (1 + a) ∧ |gapC F w| ≤ 1024 * L * (1 + a ^ 2) := by
  have ha := (norm_nonneg _).trans hD
  have bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    gap_segment_point (p := t • w) hU hmargin hhom hreg hunit hell hn hi hD hb hc hm hL he hs
      (mul_nonneg ht.1 hz) (by
        change t * w.1 * (1 + a) + ‖t • w.2‖ ≤ ε
        rw [norm_smul, Real.norm_of_nonneg ht.1, mul_assoc, ← mul_add]
        exact (mul_le_of_le_one_left (by positivity) ht.2).trans hw)
  have hreg' := fun t ht => (bounds t ht).1
  exact ⟨hreg', gapP_isSymmetric hreg',
    gapP_bounds hreg' (fun t ht => (bounds t ht).2.1),
    norm_gapB_le hreg' (by positivity) (fun t ht => (bounds t ht).2.2.1),
    abs_gapC_le hreg' (fun t ht => (bounds t ht).2.2.2)⟩

end RemovableSingularityLean.LocalGeometry
