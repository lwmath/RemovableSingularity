/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteInnerPiece
public import RemovableSingularityLean.RemovalCriteria.SlideDisksStability
import RemovableSingularityLean.FiniteGenus.DirectionAreaWulff

/-!
# One cylindrical boundary value problem suffices

§3. Fix the tolerance for the comparison argument before
choosing the boundary data. At each sufficiently small scale, a solution
family with those data removes the puncture on the entire surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1

theorem white_single_disk {S : Set E3} {F : E3 → E3 → ℝ} {C l : ℝ}
    (hl : 0 < l) (hs : embedded_surface S)
    (hp : proper_in S (B \ {0})) (hstat : stationary (N := E3) F S (B \ {0}))
    (h0 : (0 : E3) ∈ closure S)
    (h : ∀ y ∈ K,
      (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
      (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
      ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧
        ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (hC : 0 ≤ C) (htrace :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : E3, ‖n‖ = 1 →
      ∀ j : ℂ →ₗᵢ[ℝ] E3, (∀ w : E3, ⟪w,n⟫ = 0 ↔ ∃ z, j z = w) →
      ∀ b : ℝ → ℝ, ContDiff ℝ 2 b →
      (∀ t, |deriv b t| ≤ 1 ∧ |deriv (deriv b) t| ≤ 1) →
      (∀ t, let p := r • (j (Circle.exp t).val + b t • n)
        p ∈ S ∧ r ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * r ∧ ‖surfaceProjection hs p n‖ ≤ 1 / 2) →
      ∀ t s : ℝ, |s - t| < 1 / 64 →
        |deriv (deriv b) s - deriv (deriv b) t| ≤ 2000 * (C + 1) * Real.sqrt |s - t|) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∃ (n : E3) (j : ℂ →ₗᵢ[ℝ] E3) (a : Circle → ℝ),
        ‖n‖ = 1 ∧ (∀ z : E3, ⟪z,n⟫ = 0 ↔ ∃ u, j u = z) ∧
        Continuous a ∧ (∀ u, |a u| ≤ ε) ∧
        (let b := fun t => a (Circle.exp t)
         ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ ε ∧ |deriv (deriv b) t| ≤ ε) ∧
         ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ ε * |s - t| ^ (1 / 4 : ℝ)) ∧
        ∀ v : ℝ → E3 → ℝ, comparisonDisks (fun y => F (h • y)) n v d →
          (∀ u : Circle, v 0 (j u.val) = a u) →
          v 0 0 = 0 ∧ S =ᶠ[𝓝 (0 : E3)] (fun x : E3 => h • x) '' puncturedDisk n (v 0) ∧
          embedded_surface (insert 0 S) ∧ stationary (N := E3) F (insert 0 S) B ∧
          ∀ V : Set E3, IsOpen V → V ⊆ B → stable (N := E3) F S (V \ {0}) →
            stable (N := E3) F (insert 0 S) V := by
  obtain ⟨m, L, hm, hL, hb⟩ := compact_wulff_bounds (G := F)
    (fun x hx n hn => (h x hx).1 n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))
    (fun x hx n hn => hl.trans_le ((h x hx).2.2 n hn).1)
    (fun x hx n hn v hv hv' =>
      (mul_pos hl (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv'))).trans_le
        (((h x hx).2.2 n hn).2 v hv))
  obtain ⟨d, h₀, hd, hh₀, hfill⟩ := stable_extension_of_one_comparison_piece (G := F) hm hL
    (fun y hy => (h y (ball_subset_closedBall hy)).2.1)
    (fun y hy => (h y (ball_subset_closedBall hy)).1)
    (fun y hy n hn => (hb y (ball_subset_closedBall hy) n hn).1)
    (fun y hy n hn v hv => ((hb y (ball_subset_closedBall hy) n hn).2.1 v hv).1)
    (fun y hy n hn => (hb y (ball_subset_closedBall hy) n hn).2.2)
  refine ⟨d, hd, ?_⟩
  intro ε hε
  filter_upwards [white_inner_piece hs hp h0 hdec hC htrace ε hε, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh₀)] with r hpiece hr hr'
  obtain ⟨n, j, a, U, hn, hj, ha, h₁, h₂, ho, hcy, hz, hbdy⟩ := hpiece
  refine ⟨n, j, a, hn, hj, ha, h₁, h₂, ?_⟩
  intro v hv hval
  exact hfill hp hs hstat (show 0 < r from hr) (show r < h₀ from hr').le hn hv
    U ho hcy hz (hbdy (v 0) hval)

end RemovableSingularityLean.RemovalCriteria
