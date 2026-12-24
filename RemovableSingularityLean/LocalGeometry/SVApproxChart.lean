/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
import RemovableSingularityLean.LocalGeometry.SVLipPullback
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import RemovableSingularityLean.LocalGeometry.LogGapApprox
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Approximation in a single coordinate disk

§2. All lifted gradients are bounded independently of the
approximation index and converge in the chart area measure almost
everywhere. The support stays in one compact subset of the disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {M W : Set E3} {N : E3 → E3} {u : E3 → ℝ}

private theorem sv_chart_support {s k : Set E3} (hk : IsCompact k) (hks : k ⊆ s)
    (hu : ∀ y ∈ s, u y ≠ 0 → y ∈ k) : HasCompactSupport (s.domRestrict u) := by
  have hc : IsCompact ((Subtype.val : s → E3) ⁻¹' k) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hk
    · exact fun y hy => ⟨⟨y, hks hy⟩, rfl⟩
  exact HasCompactSupport.of_support_subset_isCompact hc fun x hx => hu x x.property hx

local notation "Jet" => ℝ × (Plane →L[ℝ] ℝ)
local notation "Domain" => Plane × (ℝ × (Plane →L[ℝ] ℝ))

private theorem sv_chart_bound (p : SVPatch M N) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ball 0 p.r, ∀ w : Plane → ℝ, ‖(w x,D w x)‖ ≤ R →
      ‖(w x, svGrad p.X w x)‖ ≤ B := by
  let V := fun z : Domain => (z.2.1, ∑ i, z.2.2 (b i) • joDual p.X i z.1)
  let k := closedBall (0 : Plane) p.r ×ˢ closedBall (0 : Jet) R
  have hk : IsCompact k := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc : ContinuousOn V k := by
    refine continuous_snd.fst.continuousOn.prodMk (continuousOn_finsetSum _ fun i _ =>
      (continuous_snd.snd.clm_apply continuous_const).continuousOn.smul ?_)
    have hd : ContinuousOn (joDual p.X i) (closedBall 0 p.r) := fun x hx =>
      ((jo_dual (p.hc x hx) (p.hi x hx) (fun j => p.ht x hx (b j))).1 i).continuousAt.continuousWithinAt
    exact hd.comp continuousOn_fst fun _ hx => hx.1
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨max 0 B, le_max_left _ _, fun x hx w hw =>
    le_trans (hB (x,w x,D w x) ⟨ball_subset_closedBall hx, ?_⟩) (le_max_right _ _)⟩
  rwa [mem_closedBall, dist_zero_right]

/-- Compactly supported coordinate approximations and bounds in surface norm. -/
theorem sv_chart_approx (p : SVPatch M N) {k : Set E3}
    (hk : IsCompact k) (hks : k ⊆ M ∩ p.O) (hu : ∀ y ∈ M, u y ≠ 0 → y ∈ k)
    (hl : ∃ C, LipschitzOnWith C u M) :
    ∃ (w : ℕ → Plane → ℝ) (K : Set Plane) (B : ℝ),
      IsCompact K ∧ K ⊆ ball 0 p.r ∧ 0 ≤ B ∧
      (∀ n, ContDiff ℝ 1 (w n) ∧ tsupport (w n) ⊆ K ∧
        ∀ x ∈ ball 0 p.r, ‖(w n x, svGrad p.X (w n) x)‖ ≤ B) ∧
      (∀ᵐ x ∂(gapParamArea p.X).restrict (ball 0 p.r),
        DifferentiableAt ℝ (u ∘ p.X) x ∧
        Tendsto (fun n => (w n x, svGrad p.X (w n) x)) atTop
          (𝓝 (u (p.X x), svGrad p.X (u ∘ p.X) x))) := by
  have hx : p.X '' ball 0 p.r ⊆ M := p.hiso ▸ inter_subset_left
  obtain ⟨L, hL⟩ := hl
  obtain ⟨hs, P, hP⟩ := sv_lipschitz_pullback p.hc (sv_patch_inj p)
    (sv_chart_support hk (p.hiso ▸ hks) (fun y hy => hu y (hx hy))) ⟨L,hL.mono hx⟩
  obtain ⟨w, K, C, R, hK, hKb, -, hw, hlim⟩ :=
    exists_gap_test_approx isOpen_ball (gapParamArea_ac p.X _) hs ⟨P,hP⟩
  obtain ⟨B,hB,hb⟩ := sv_chart_bound p (max R C)
  refine ⟨w, K, B, hK, hKb, hB, ?_, ?_⟩
  · intro n
    obtain ⟨-, hd, ht, hC, hR⟩ := hw n
    refine ⟨hd, ht, fun x hx => hb x hx (w n) ?_⟩
    rw [Prod.norm_def]
    exact max_le_max (hR x) (norm_fderiv_le_of_lipschitz ℝ hC)
  · have hd := (hP.ae_differentiableWithinAt_of_mem (μ := volume)).filter_mono
      (gapParamArea_ac p.X (ball 0 p.r)).ae_le
    filter_upwards [ae_restrict_mem measurableSet_ball, hd, hlim] with x hx hd' hl'
    have hc : Continuous (fun z : Plane →L[ℝ] ℝ => ∑ i, z (b i) • joDual p.X i x) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_id.clm_apply continuous_const).smul continuous_const
    exact ⟨(hd' hx).differentiableAt (isOpen_ball.mem_nhds hx),
      hl'.1.prodMk_nhds ((hc.tendsto _).comp hl'.2)⟩

end RemovableSingularityLean.LocalGeometry
