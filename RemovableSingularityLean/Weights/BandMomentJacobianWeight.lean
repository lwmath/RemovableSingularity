/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCenters
public import RemovableSingularityLean.IntrinsicFlux.FluxCutProductAE
import RemovableSingularityLean.OneSidedCurvature.TubeCutLocal
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The annular Jacobian weight

§7. An unreachable component has identically zero real
radius. On a component with a center, the intrinsic estimate gives
the same bound across cell boundaries. No separation constant enters
the cost of differentiating the test.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped ENNReal NNReal

variable {S P : Set E3} {d k : ℝ}

private theorem band_moment_jacobian_radius (hs : embedded_surface S) :
    let s := fluxRadius S P d k
    LocallyLipschitzOn S s ∧ ∀ x ∈ S, ‖gapBaseGradient S s x‖ ≤ 4 := by
  intro s
  have he (x y : E3) : edist (s y) (s x) ≤ intrinsicEDist S x y := by
    by_cases h : intrinsicEDist S x y = ⊤
    · rw [h]; exact le_top
    by_cases hx : fluxEnvelope S P d k x < ⊤
    · have hy := (flux_envelope_step S P d k y x).trans_lt (ENNReal.add_lt_top.mpr
        ⟨hx,lt_top_iff_ne_top.mpr h⟩)
      rw [edist_comm]
      exact flux_radius_lipschitz hx hy
    have hy : ¬ fluxEnvelope S P d k y < ⊤ := by
      intro hy
      rw [intrinsicEDist_comm] at h
      exact hx ((flux_envelope_step S P d k x y).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hy,lt_top_iff_ne_top.mpr h⟩))
    simp [s,fluxRadius,not_lt_top_iff.mp hx,not_lt_top_iff.mp hy]
  constructor
  · intro x hx
    obtain ⟨B,hB,hcmp⟩ := tube_cut_local hs hx
    refine ⟨4,B,hB,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
    have h := (he z y).trans (hcmp z hz y hy)
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity),dist_comm z y] at h
    simpa using h
  · intro x hx
    simpa using tube_cut_gradient (u := s) hs hx (by norm_num : (0:ℝ) ≤ 1)
      (by filter_upwards with y using by simpa using he x y)

private theorem band_moment_jacobian_local {v : E3 → ℝ} (hv : LocallyLipschitzOn S v) :
    ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ L, LipschitzOnWith L v (S ∩ U) := by
  intro x hx
  obtain ⟨L,V,hV,hL⟩ := hv hx
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  exact ⟨U,hU,L,hL.mono (by rw [inter_comm]; exact hu)⟩

theorem band_moment_jacobian_weight {f n : E3 → ℝ}
    (hs : embedded_surface S) (hf : ∃ L, LipschitzOnWith L f S)
    (hk : HasCompactSupport (S.domRestrict f)) (hn : LocallyLipschitzOn S n)
    (hu : ∀ x ∈ S, |n x| ≤ 1)
    (hc : ∀ᵐ x ∂(surfaceMeasure E3).restrict S,
      f x ≠ 0 → fluxRadius S P d k x * ‖gapBaseGradient S n x‖ ≤ 4) :
    let s := fluxRadius S P d k
    let a := (f * s)^2 * n
    HasCompactSupport (S.domRestrict a) ∧ (∃ L, LipschitzOnWith L a S) ∧
      ∀ᵐ x ∂(surfaceMeasure E3).restrict S, ‖gapBaseGradient S a x‖ ≤
        |s x*f x| * (16 * |f x| + 2*s x*‖gapBaseGradient S f x‖) := by
  intro s a
  have loc {v : E3 → ℝ} (h : ∃ L, LipschitzOnWith L v S) : LocallyLipschitzOn S v :=
    fun _ _ => ⟨_,S,self_mem_nhdsWithin,h.choose_spec⟩
  obtain ⟨hl,hd⟩ := band_moment_jacobian_radius (P := P) (d := d) (k := k) hs
  obtain ⟨hk',hb⟩ := (tube_product_lip hk hf (band_moment_jacobian_local hl)).1
  obtain ⟨ha,ha'⟩ := (tube_product_lip hk' hb (band_moment_jacobian_local hn)).2
  obtain ⟨_,hb'⟩ := (tube_product_lip hk' hb
    (band_moment_jacobian_local (loc hb))).1
  refine ⟨ha,ha',?_⟩
  have h := (loc hb)
  filter_upwards [flux_cut_product_ae hs (loc hf) hl,
    flux_cut_product_ae hs h h,flux_cut_product_ae hs (loc hb') hn,
    ae_restrict_mem (measurableSet_gap_surface hs),hc] with x h₁ h₂ h₃ hx h₄
  have hpos : 0 ≤ s x := ENNReal.toReal_nonneg
  have he : |(f*s) x| = s x * |f x| := by
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg hpos,mul_comm]
  change ‖gapBaseGradient S ((f*s)*(f*s)*n) x‖ ≤ _ at h₃
  unfold a
  rw [sq]
  refine h₃.trans ?_
  rw [Pi.mul_apply,abs_mul,he]
  rw [he] at h₂
  rw [abs_of_nonneg hpos] at h₁
  rw [abs_mul,abs_of_nonneg hpos]
  have h₅ := mul_le_mul_of_nonneg_right (hu x hx) (norm_nonneg
    (gapBaseGradient S ((f*s)*(f*s)) x))
  have h₆ : s x * |f x| * (s x * |f x|) * ‖gapBaseGradient S n x‖ ≤
      s x * |f x| * (4 * |f x|) := by
    by_cases hz : f x = 0
    · simp [hz]
    linarith only [mul_le_mul_of_nonneg_left (h₄ hz) (show 0 ≤ s x * |f x|^2 by positivity)]
  have h₇ := mul_le_mul_of_nonneg_left (hd x hx) (abs_nonneg (f x))
  have h₈ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add le_rfl h₇))
    (mul_nonneg hpos (abs_nonneg (f x)))
  rw [one_mul] at h₅
  refine (add_le_add (h₅.trans (h₂.trans (add_le_add h₈ h₈))) h₆).trans ?_
  linarith only [mul_nonneg hpos (sq_nonneg |f x|)]

end RemovableSingularityLean.Weights
