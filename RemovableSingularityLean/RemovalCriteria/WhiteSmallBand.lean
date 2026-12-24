/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
import Mathlib.Tactic.Linarith

/-!
# Rescaled annuli and limiting radial directions

§3. The radial angle estimate and curvature decay hold
uniformly on the compact band between radii r/2 and 2r, in units of r.
In particular a limiting radial direction lies in any limiting tangent
plane along the same sequence of points.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3}

/-- Compactness of the band and uniform bounds for its rescaled curvature
and the normal component of the rescaled position. -/
theorem white_small_band (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let K := {z ∈ S | ‖z‖ ∈ Icc (r j / 2) (2 * r j)}
      IsCompact K ∧ ∀ z ∈ K, r j * gapBaseCurvature S z ≤ ε ∧
        ‖(r j)⁻¹ • z - surfaceProjection hs z ((r j)⁻¹ • z)‖ ≤ ε := by
  have ha := (white_radial_angle hs hp hdec).2 (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hdec.eventually (gt_mem_nhds (half_pos hε))).and ha)
  have ht : Tendsto (fun j => 2 * r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr0.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hδ), ht.eventually (gt_mem_nhds zero_lt_one)]
    with j hj hj'
  intro K
  constructor
  · have he : K = S ∩ whiteAnnulus (r j) := by
      ext z
      simp only [K, mem_ofPred_eq, mem_inter_iff, whiteAnnulus_mem_iff, mem_Icc]
    rw [he]
    exact hp.isCompact_inter_annulus (half_pos (hr j)) hj'
  rintro z ⟨hz, hl, hu⟩
  obtain ⟨hc, hangle⟩ := hbound ⟨mem_ball_zero_iff.mpr (hu.trans_lt hj), hz⟩
  constructor
  · have h := mul_le_mul_of_nonneg_right hl (gapBaseCurvature_nonneg S z)
    linarith only [h, hc]
  · obtain ⟨n, φ, hφ⟩ := exists_normal_chart hs hz
    have ha' := (div_lt_iff₀ ((half_pos (hr j)).trans_le hl)).mp (hangle n φ hφ)
    rw [map_smul, ← smul_sub, hφ.project hs, sub_sub_cancel, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos (hr j), norm_smul, hφ.1, mul_one, Real.norm_eq_abs,
      inv_mul_le_iff₀ (hr j)]
    exact ha'.le.trans (by linarith only [mul_le_mul_of_nonneg_left hu hε.le])

/-- Orthogonality in the limit uses the same points for the position
and the approximating normals. -/
theorem white_limit_orthogonal (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    {x : ℕ → E3} {p n : E3} (hx : ∀ j, x j ∈ S) (hx' : ∀ j, ‖x j‖ = r j)
    (hxlim : Tendsto (fun j => (r j)⁻¹ • x j) atTop (𝓝 p)) (hn : ‖n‖ = 1)
    (hpn : Tendsto (fun j => surfaceProjection hs (x j) n) atTop (𝓝 0)) :
    ⟪p, n⟫ = 0 := by
  let v := fun j => (r j)⁻¹ • x j
  have ht : Tendsto (fun j => ⟪v j, n⟫ - ⟪v j, surfaceProjection hs (x j) n⟫)
      atTop (𝓝 ⟪p, n⟫) := by
    simpa only [inner_zero_right, sub_zero] using
      (hxlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := n))).sub (hxlim.inner (𝕜 := ℝ) hpn)
  apply tendsto_nhds_unique ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [white_small_band hs hp hdec hr hr0 (ε / 2) (half_pos hε)] with j hj
  have hpj : ‖v j - surfaceProjection hs (x j) (v j)‖ ≤ ε / 2 := by
    refine (hj.2 (x j) ⟨hx j, ?_⟩).2
    rw [hx', mem_Icc]
    exact ⟨(half_lt_self (hr j)).le, by linarith only [hr j]⟩
  have he : ⟪v j, surfaceProjection hs (x j) n⟫ = ⟪surfaceProjection hs (x j) (v j), n⟫ := by
    obtain ⟨f, hf⟩ := hs (x j) (hx j)
    rw [surfaceProjection_of_equation hs (hx j) hf, Submodule.inner_starProjection_left_eq_right]
  rw [dist_zero_right, he, ← inner_sub_left]
  apply (norm_inner_le_norm _ _).trans_lt
  rw [hn, mul_one]
  exact hpj.trans_lt (half_lt_self hε)

end RemovableSingularityLean.RemovalCriteria
