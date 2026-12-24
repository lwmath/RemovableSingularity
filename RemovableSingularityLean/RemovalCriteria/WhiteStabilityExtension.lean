/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteScaledApproximation
import RemovableSingularityLean.RemovalCriteria.WhiteApproximateScale
import RemovableSingularityLean.RemovalCriteria.WhiteApproximateChart
import RemovableSingularityLean.RemovalCriteria.WhiteStablePatch

/-!
# Stability on every ambient open subset after extension

§1 and §3. Once the relative closure is embedded and stationary,
localize only the comparison of the two second variations. The original
test field may reach outside the chart. The same proof works for a
disconnected surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set Bundle Manifold LocalGeometry
open scoped ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1

private theorem restore_approximation {F : E3 → E3 → ℝ} {S : Set E3} {p : E3} {t : ℝ}
    (ht : 0 < t)
    (h : whiteApproximation (N := E3) (fun y => F (p + t • y))
      ((fun y : E3 => p + t • y) ⁻¹' S) B 0) :
    whiteApproximation (N := E3) F S (ball p t) p := by
  let a := fun y : E3 => p + t • y
  let b := fun y : E3 => -(t⁻¹ • p) + t⁻¹ • y
  have ha (y : E3) : a (b y) = y := by
    simp [a, b, smul_add, smul_inv_smul₀ ht.ne']
  have hb (y : E3) : b (a y) = y := by
    simp [a, b, smul_add, inv_smul_smul₀ ht.ne']
  have him (U : Set E3) : b '' U = a ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact show a (b y) ∈ U from (ha y).symm ▸ hy
    · exact fun hx => ⟨a x, hx, hb x⟩
  have hB : b '' ball p t = B := by
    rw [him]
    ext x
    rw [mem_preimage, mem_ball, dist_eq_norm, mem_ball_zero_iff]
    simp only [a, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_iff_lt_one_right ht)
  have hb₀ : b p = 0 := neg_add_cancel _
  have hs : whiteApproximation (N := E3) (fun y => F (a y))
      (b '' S) (b '' ball p t) (b p) := by
    rw [hB, him, hb₀]
    exact h
  have hf := white_approximate_scale (G := fun y => F (a y)) (x₀ := -(t⁻¹ • p))
    (p := p) (S := S) (V := ball p t) (inv_pos.mpr ht) hs
  change whiteApproximation (N := E3) (fun y => F (a (b y))) S (ball p t) p at hf
  simpa only [ha] using hf

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N}

theorem white_stability_extension (hG : elliptic_integrand G)
    (ho : IsOpen Ω) (hΩ : p ∈ Ω) (hp : proper_in S (Ω \ {p})) (ha : p ∈ closure S)
    (hs : embedded_surface (closure S ∩ Ω)) (hstat : stationary G (closure S ∩ Ω) Ω) :
    ∀ V : Set N, IsOpen V → V ⊆ Ω → stable G S (V \ {p}) → stable G (closure S ∩ Ω) V := by
  let e := chartAt E3 p
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hep : p ∈ e.source := mem_chart_source E3 p
  obtain ⟨t,ht,htest⟩ :=
    white_scaled_approximation he hep hG ho hΩ hs hstat ⟨ha,hΩ⟩
  have hlocal := white_approximate_chart he hep hG
    (restore_approximation (F := fun y v => chartIntegrand e G (y,v)) ht htest)
  rw [closure_inter_eq_insert hp hΩ ha] at hlocal ⊢
  intro V hV _ h
  by_cases hv : p ∈ V
  · exact white_stable_patch hG hV hv
      (Filter.inter_mem (e.open_source.mem_nhds hep)
        ((e.continuousAt hep).preimage_mem_nhds (ball_mem_nhds _ ht))) h hlocal
  · exact h.insert_of_notMem (fun hz => (hp.1 hz).2 rfl) hv

end RemovableSingularityLean.RemovalCriteria
