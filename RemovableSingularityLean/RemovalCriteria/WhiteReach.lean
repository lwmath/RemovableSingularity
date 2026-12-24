/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Positivity

/-!
# Propagation around the limiting great circle

§3. Local propagation in the limiting plane makes reachability
locally constant on its unit circle. This keeps the original sequence
of radii throughout the circle.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus Submodule
open scoped RealInnerProductSpace InnerProductSpace

variable {S : Set E3}

/-- Along the given scales the surface approaches the point `w` with
limiting normal line spanned by `n`. The two approximations use a
common point in the rescaled band. -/
@[expose] def whiteReach (hs : embedded_surface S) (r : ℕ → ℝ) (n w : E3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ z ∈ S,
    ‖z‖ ∈ Icc (r j / 2) (2 * r j) ∧ ‖(r j)⁻¹ • z - w‖ < ε ∧
    ‖surfaceProjection hs z n‖ < ε

/-- One starting point and propagation over chords of length less than
`1 / 8` suffice to reach the whole perpendicular unit circle. -/
theorem white_reach_circle (hs : embedded_surface S) {n p : E3}
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hpn : ⟪p, n⟫ = 0)
    (r : ℕ → ℝ) (hstart : whiteReach hs r n p)
    (hstep : ∀ u w : E3, ‖u‖ = 1 → ⟪u, n⟫ = 0 → ‖w‖ = 1 → ⟪w, n⟫ = 0 →
      ‖u - w‖ < 1 / 8 → whiteReach hs r n u → whiteReach hs r n w) :
    ∀ w : E3, ‖w‖ = 1 → ⟪w, n⟫ = 0 → whiteReach hs r n w := by
  let K := (ℝ ∙ n)ᗮ
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hk : Module.finrank ℝ K = 2 :=
    finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hr := Module.one_lt_rank_of_one_lt_finrank (show 1 < Module.finrank ℝ K by
    rw [hk]
    exact one_lt_two)
  let C := sphere (0 : K) 1
  have : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr (0 : K) 1)
  let F : C → E3 := fun u => u.val.val
  have hu (u : C) : ‖F u‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have ho (u : C) : ⟪F u, n⟫ = 0 := mem_orthogonal_singleton_iff_inner_left.mp u.val.property
  have hnear (u w : C) (h : dist u w < 1 / 8) :
      whiteReach hs r n (F u) → whiteReach hs r n (F w) := by
    apply hstep _ _ (hu u) (ho u) (hu w) (ho w)
    rw [← dist_eq_norm]
    exact h
  have hc : IsLocallyConstant (fun u : C => whiteReach hs r n (F u)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    filter_upwards [ball_mem_nhds u (show (0 : ℝ) < 1 / 8 by positivity)] with w hw
    exact propext ⟨hnear w u hw, hnear u w (by rw [dist_comm]; exact hw)⟩
  let point (w : E3) (hw : ‖w‖ = 1) (hwn : ⟪w, n⟫ = 0) : C :=
    ⟨⟨w, mem_orthogonal_singleton_iff_inner_left.mpr hwn⟩, mem_sphere_zero_iff_norm.mpr hw⟩
  intro w hw hwn
  exact (hc.apply_eq_of_preconnectedSpace (point p hp hpn) (point w hw hwn)).mp hstart

end RemovableSingularityLean.RemovalCriteria
