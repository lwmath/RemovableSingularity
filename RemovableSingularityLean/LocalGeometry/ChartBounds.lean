/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
public import RemovableSingularityLean.LocalGeometry.ChartCompact
import RemovableSingularityLean.LocalGeometry.ChartRadial
import RemovableSingularityLean.LocalGeometry.ChartHessian

/-!
# Uniform anisotropy in a Euclidean chart

§2. The metric and its inverse are allowed to vary. Obtain
strict ellipticity by removing the radial part in the Riemannian fiber
and take extrema only after passing to Euclidean directions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter
open scoped Topology RealInnerProductSpace ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The vertical Hessian of the full coordinate integrand is positive
in each nonzero direction perpendicular to its unit normal. -/
theorem chartIntegrand_hessian_pos
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) {x n w : E3} (hx : x ∈ e.target)
    (hn : ‖n‖ = 1) (hw : ⟪n, w⟫ = 0) (hw' : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (chartIntegrand e G)) (x, n) (0, w) (0, w) := by
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hB := (chartNormal_bijective he hs hx).1
  have hne : chartNormal e x n ≠ 0 := fun h => hn' (hB (h.trans (map_zero _).symm))
  have hc : ∀ q, q ≠ 0 → ContDiffAt ℝ 2 (G (e.symm x)) q :=
    fun q hq => (contDiffAt_integrand_fiber hG _ hq).of_le (by decide)
  have hp := chart_oblique_hessian_pos (hG.1 (e.symm x)) hc
    (fun _ hq _ ho hv => hG.hessian_pos _ hq ho hv) hB hn hw hw'
  have hf := (contDiffAt_chartIntegrand he hs hG hx hn').of_le (m := 2) (by decide)
  rw [chart_hessian_congruence (B := chartNormal e x) (c := chartWeight e x) hf (hc _ hne)
    (fun _ => rfl)]
  exact mul_pos (chartWeight_pos he hs hx) hp

/-- Uniform comparability, joint derivatives through order three and
the lower ellipticity bound, on an arbitrary compact subchart. -/
theorem chartIntegrand_bounds
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target) :
    let F := chartIntegrand e G
    ∃ m L : ℝ, 0 < m ∧ 0 < L ∧ ∀ x ∈ k, ∀ n : E3, ‖n‖ = 1 →
      (m ≤ F (x, n) ∧ F (x, n) ≤ L) ∧
      (‖fderiv ℝ F (x, n)‖ ≤ L ∧ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ F) (x, n)) ≤ L ∧
        ‖iteratedFDeriv ℝ 3 F (x, n)‖ ≤ L) ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        m * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) (x, n) (0, w) (0, w) := by
  intro F
  refine chart_compact_bounds hk ?_ ?_ ?_
  · intro x hx n hn
    exact contDiffAt_chartIntegrand he hs hG (hsub hx)
      (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  · intro x hx n hn
    refine mul_pos (chartWeight_pos he hs (hsub hx)) (hG.pos _ ?_)
    intro hz
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
      ((chartNormal_bijective he hs (hsub hx)).1 (hz.trans (map_zero _).symm))
  · exact fun _ hx _ hn _ hw hw' => chartIntegrand_hessian_pos he hs hG (hsub hx) hn hw hw'

end RemovableSingularityLean.LocalGeometry
