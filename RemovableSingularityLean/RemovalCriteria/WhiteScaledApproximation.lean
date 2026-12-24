/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteApproximate
public import RemovableSingularityLean.LocalGeometry.ChartScaleStationary
import RemovableSingularityLean.LocalGeometry.ChartEllipticity
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.NormNum

/-!
# Small cutoff error in a chart of the filled surface

§1 and §3. Take a chart of the actual extension, keeping the
entire chart image as the surface of integration. Only the test window
needs to lie in the scaled ball. No genus bound is used.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry
open scoped ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N}

theorem white_scaled_approximation
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hep : p ∈ e.source)
    (hG : elliptic_integrand G) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hs : embedded_surface S) (hstat : stationary G S Ω) (hp : p ∈ S) :
    ∃ t : ℝ, 0 < t ∧ whiteApproximation (N := E3)
      (fun y v => chartIntegrand e G (e p + t • y, v))
      ((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) B 0 := by
  have hn := e.image_mem_nhds hep (Filter.inter_mem (e.open_source.mem_nhds hep) (ho.mem_nhds hΩ))
  obtain ⟨b, hb, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have htarget : closedBall (e p) b ⊆ e.target := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hsub hz
    exact e.map_source hu.1
  obtain ⟨l, hl, _, _, hell⟩ := chartScale_ellipticity he hG
    (isCompact_closedBall _ _) htarget one_pos
  let t := min b 1
  have ht : 0 < t := lt_min hb one_pos
  let α := fun y : E3 => e p + t • y
  let F := fun y v => chartIntegrand e G (α y, v)
  have heq (y : E3) (hy : y ∈ B) : α y ∈ closedBall (e p) b := by
    change e p + t • y ∈ closedBall (e p) b
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (mem_ball_zero_iff.mp hy).le).trans (min_le_left _ _)
  have hM : embedded_surface (e '' (S ∩ e.source)) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨f, hf⟩ := hs w hw.1
    exact ⟨_, defines_surface_at_chart (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) (e.map_source hw.2)
      (show defines_surface_at 2 f S (e.symm (e w)) by rwa [e.left_inv hw.2])⟩
  have hs' : stationary (N := E3) F (α ⁻¹' (e '' (S ∩ e.source))) B := by
    intro X hx W hw hc hW hX
    exact chartScale_stationary he hG hstat (e p) ht X hx W hw hc
      (fun y hy => hsub (heq y (hW hy))) hX
  have h0 : (0 : E3) ∈ α ⁻¹' (e '' (S ∩ e.source)) := by
    exact ⟨p, ⟨hp, hep⟩, by simp [α]⟩
  let h (y) (hy : y ∈ B) := hell (e p) t ⟨ht.le,min_le_right _ _⟩ y (heq y hy)
  refine ⟨t, ht, white_approximate (G := F) hl ?_ ?_ ?_
    (embedded_surface_dilation (p := e p) ht hM) hs' h0⟩
  · exact fun y hy n hn => ((h y hy).2.2 n hn).1.1
  · exact fun y hy => (h y hy).2.1
  · exact fun y hy z hz => ((h y hy).1 z hz).of_le (by norm_num)

end RemovableSingularityLean.RemovalCriteria
