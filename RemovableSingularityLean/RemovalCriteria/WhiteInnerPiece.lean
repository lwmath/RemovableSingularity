/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteCutBoundary
import RemovableSingularityLean.RemovalCriteria.WhiteInnerEnd
import RemovableSingularityLean.RemovalCriteria.WhiteInnerCut
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The inner comparison piece of White's argument

§3. Choose one open end of the radial product. Its boundary in
the rescaled punctured surface lies on the actual cylindrical trace,
and the end accumulates at the origin.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

theorem white_inner_piece {S : Set E3} {C : ℝ} (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (h0 : (0 : E3) ∈ closure S)
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (hC : 0 ≤ C) (htrace :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : E3, ‖n‖ = 1 →
      ∀ j : ℂ →ₗᵢ[ℝ] E3, (∀ w : E3, ⟪w,n⟫ = 0 ↔ ∃ z, j z = w) →
      ∀ b : ℝ → ℝ, ContDiff ℝ 2 b →
      (∀ t, |deriv b t| ≤ 1 ∧ |deriv (deriv b) t| ≤ 1) →
      (∀ t, let p := r • (j (Circle.exp t).val + b t • n)
        p ∈ S ∧ r ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * r ∧ ‖surfaceProjection hs p n‖ ≤ 1 / 2) →
      ∀ t s : ℝ, |s - t| < 1 / 64 →
        |deriv (deriv b) s - deriv (deriv b) t| ≤ 2000 * (C + 1) * Real.sqrt |s - t|)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let T := (fun z : E3 => h • z) ⁻¹' S
      ∃ (n : E3) (j : ℂ →ₗᵢ[ℝ] E3) (a : Circle → ℝ) (U : Set T),
        ‖n‖ = 1 ∧ (∀ z : E3, ⟪z,n⟫ = 0 ↔ ∃ u, j u = z) ∧
        Continuous a ∧ (∀ u, |a u| ≤ ε) ∧
        (let b := fun t => a (Circle.exp t)
         ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ ε ∧ |deriv (deriv b) t| ≤ ε) ∧
         ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ ε * |s - t| ^ (1 / 4 : ℝ)) ∧
        IsOpen U ∧ (∀ x ∈ U, ‖diskBase n x.val‖ < 1 ∧ |⟪n,x.val⟫| ≤ 1 / 2) ∧
        (0 : E3) ∈ closure (Subtype.val '' U) ∧
        ∀ v : E3 → ℝ, (∀ u : Circle, v (j u.val) = a u) →
          ∀ x ∈ frontier U, ‖diskBase n x.val‖ = 1 ∧
            RemovalCriteria.graphHeight n v x.val = 0 := by
  let δ := min ε (1 / 2)
  obtain ⟨R, hR, hz, h⟩ :=
    white_end_graph_holder hs hp hdec hC htrace δ (lt_min hε (by norm_num))
  obtain ⟨D, hD, _, hprod⟩ := white_regular_product hs hp hdec
  filter_upwards [h, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hD)] with r hgraph hr hr'
  intro T
  have hr₀ : 0 < r := hr
  let L := S ∩ sphere (0 : E3) (r / 2)
  obtain ⟨hcompact, ht, _⟩ := hprod (r / 2) (half_pos hr₀) ((half_lt_self hr₀).trans hr')
  let : ChartedSpace ℝ L := ht.some
  have hl : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace ℝ L
  have : CompactSpace L := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨hrR, n, hn, hheight, hcircle⟩ := hgraph
  obtain ⟨x, V, ho, hv₀, hreach⟩ := white_inner_end hs hp h0 hR.2 hr₀ hrR hz hl
  obtain ⟨U, hU, hcy, hu₀, hfront⟩ := white_inner_cut hn hr₀ hrR
    (fun z hS hle => (hheight z hS hle).1.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hr₀.le)) V ho hv₀
  let J := (Subtype.val : L → E3) '' connectedComponent x
  have hj : J ⊆ L := image_subset_iff.mpr fun y _ => y.property
  obtain ⟨j, e, w, hi, hwc, hw, hw₀, hb⟩ := hcircle J hj
    (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
    (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn) (by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_nhds_subtype_iff_nhdsWithin.mp (isOpen_connectedComponent.mem_nhds hy))
  obtain ⟨a, ha, ha₀, ⟨hc, h₁, h₂⟩, hvalue⟩ :=
    white_cut_boundary hr₀ hn j e w hi hwc hw hw₀ hb
  have hδε : δ ≤ ε := min_le_left _ _
  refine ⟨n, j, a, U, hn, hi, ha, fun u => (ha₀ u).trans hδε,
    ⟨hc, fun t => ⟨(h₁ t).1.trans hδε, (h₁ t).2.trans hδε⟩,
      fun t s => (h₂ t s).trans (mul_le_mul_of_nonneg_right hδε (by positivity))⟩,
    hU, hcy, hu₀, ?_⟩
  intro v hv y hy
  obtain ⟨hbdy, hnorm, z, hzV, heq⟩ := hfront y hy
  refine ⟨hbdy, hvalue v hv y.val ⟨⟨y.property, ?_⟩, hnorm, ?_⟩⟩
  · have hh : ‖r • diskBase n y.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le, hbdy, mul_one]
    rw [mem_ofPred_eq, real_inner_comm n (r • y.val), real_inner_smul_right,
      ← smul_smul, ← smul_sub]
    exact hh
  · rw [← heq]
    exact hreach z hzV

end RemovableSingularityLean.RemovalCriteria
