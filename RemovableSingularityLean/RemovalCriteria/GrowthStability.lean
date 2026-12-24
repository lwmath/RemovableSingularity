/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.LocalGeometry.TSNormal
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Scalar stability on the punctured unit ball

§3. The closed unit ball gives uniform bounds for the second
and third derivatives at all unit normals. Properness supplies a normal
and compact relative support for the ambient tests.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "μ" => surfaceMeasure E3

theorem growth_stability {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ K, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hh : ∀ y ∈ K, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hb : ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hell : ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hst : stable F S P₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ P₀ → (∫ x in S ∩ P₀, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ P₀, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ) := by
  let T := K ×ˢ sphere (0 : E3) 1
  have hc : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have h (z) (hz : z ∈ T) : ContDiffAt ℝ 3 (Function.uncurry F) z :=
    hf z.1 hz.1 _ (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz.2).trans_ne one_ne_zero))
  have h₂ : ContinuousOn (iteratedFDeriv ℝ 2 (Function.uncurry F)) T :=
    fun z hz => ((h z hz).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have h₃ : ContinuousOn (iteratedFDeriv ℝ 3 (Function.uncurry F)) T :=
    fun z hz => ((h z hz).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn (h₂.prodMk h₃)
  let L := max 1 A
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hjet (y) (hy : y ∈ P₀) (n : E3) (hn : ‖n‖ = 1) :
      ‖D (D (Function.uncurry F)) (y, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y, n)‖ ≤ L := by
    have hz : (y, n) ∈ T := ⟨ball_subset_closedBall hy.1, mem_sphere_zero_iff_norm.mpr hn⟩
    simpa only [Prod.norm_def, max_le_iff, ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] using (hA _ hz).trans (show A ≤ L from le_max_right _ _)
  obtain ⟨N, _, hN, hn⟩ := ts_normal hs hp
  refine ⟨(L ^ 2 / l + 3 * L) / (l / 2), by positivity, ?_⟩
  intro φ hφ hk ht
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hφ one_ne_zero
  refine higher_patch_stability hl (fun y hy => hb y (ball_subset_closedBall hy))
    (fun y hy => hh y (ball_subset_closedBall hy)) (fun y hy => hf y (ball_subset_closedBall hy))
    (fun y hy => hell y (ball_subset_closedBall hy)) hL.le hjet hs hp.1
    (isOpen_ball.sdiff isClosed_singleton) sdiff_subset hstat hst ?_ φ ?_ ⟨B, hB.lipschitzOnWith⟩
  · exact fun _ _ _ _ => ⟨N, hN.mono inter_subset_left, fun y hy => hn y hy.1⟩
  · have hsupp : IsCompact ((Subtype.val : (S ∩ P₀ : Set E3) → E3) ⁻¹' tsupport φ) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_val,
        inter_comm, inter_assoc, inter_eq_right.mpr ht]
      exact hp.isCompact_inter hk ht
    exact HasCompactSupport.of_support_subset_isCompact hsupp fun _ hx => subset_tsupport φ hx

end RemovableSingularityLean.RemovalCriteria
