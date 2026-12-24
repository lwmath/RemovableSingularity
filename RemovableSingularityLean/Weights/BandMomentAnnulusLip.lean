/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFlux
import RemovableSingularityLean.OneSidedCurvature.TubeCutLocal
import RemovableSingularityLean.IntrinsicFlux.FluxCutNear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Local Lipschitz bounds for both annular tests

§7. The intrinsic distance controls the selected
radius across interfaces. The cutoff kills the tests wherever a positive
weight or a finite selected radius is unavailable.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux Real
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

private theorem band_moment_annulus_local {S V K P : Set E3} {H d k : ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (ho : IsOpen V) (hsel : FluxTurnSelection S V K H d k P A T) :
    let s := fluxRadius S P d k
    ∀ x ∈ S ∩ V, 0 < s x ∧ ContinuousWithinAt s S x ∧
      ∃ U ∈ 𝓝[S] x, LipschitzOnWith 4 s U := by
  intro s x h
  obtain ⟨hx,hv⟩ := h
  have hs₀ : 0 < s x := (flux_cut_window hsel ⟨hx,hv⟩
    (show (1/8:ℝ) ∈ Ioc (0:ℝ) (1/8) from ⟨by norm_num,le_rfl⟩)).1
  obtain ⟨B,hB,hcmp⟩ := tube_cut_local hs hx
  let U := B ∩ (S ∩ V)
  have hU : U ∈ 𝓝[S] x :=
    inter_mem hB (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv)))
  have hs' : LipschitzOnWith 4 s U := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have h₀ := (hsel.2.2.2.2.2.2.2.1 y hy.2 z hz.2).trans (hcmp y hy.1 z hz.1)
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₀
    simpa using h₀
  have hsc : ContinuousWithinAt s S x :=
    (hs'.continuousOn x (mem_of_mem_nhdsWithin hx hU)).mono_of_mem_nhdsWithin hU
  exact ⟨hs₀,hsc,U,hU,hs'⟩

theorem band_moment_annulus_continuous {S V K P : Set E3} {H d k : ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (ho : IsOpen V) (hsel : FluxTurnSelection S V K H d k P A T) :
    let s := fluxRadius S P d k
    ContinuousOn s (S ∩ V) ∧ ∀ x ∈ S ∩ V, 0 < s x := by
  have h := band_moment_annulus_local hs ho hsel
  exact ⟨fun x hx => (h x hx).2.1.mono inter_subset_left,fun x hx => (h x hx).1⟩

private theorem band_moment_annulus_comp {S : Set E3} {χ W s : E3 → ℝ} {x : E3}
    {D : ℝ × ℝ × ℝ → ℝ} {U : Set E3}
    (hx : x ∈ S) (hχ : LocallyLipschitzOn S χ) (hw : LocallyLipschitzOn S W)
    (hsc : ContinuousWithinAt s S x) (hU : U ∈ 𝓝[S] x) (hs' : LipschitzOnWith 4 s U)
    (hD : ContDiffAt ℝ 1 D (χ x,W x,s x)) :
    ∃ B, ∃ t ∈ 𝓝[S] x, LipschitzOnWith B (fun y => D (χ y,W y,s y)) t := by
  obtain ⟨_,U₁,hU₁,hχ'⟩ := hχ hx
  obtain ⟨_,U₂,hU₂,hw'⟩ := hw hx
  let z := fun y => (χ y,W y,s y)
  obtain ⟨_,L,hL,hD'⟩ := hD.exists_lipschitzOnWith
  have hwc : ContinuousWithinAt W S x :=
    (hw'.continuousOn x (mem_of_mem_nhdsWithin hx hU₂)).mono_of_mem_nhdsWithin hU₂
  have hz : ContinuousWithinAt z S x :=
    (hχ.continuousOn x hx).prodMk_nhds (hwc.prodMk_nhds hsc)
  let C := U₁ ∩ (U₂ ∩ U)
  have hC : C ∈ 𝓝[S] x := inter_mem hU₁ (inter_mem hU₂ hU)
  have hzc := (hχ'.mono (show C ⊆ U₁ from inter_subset_left)).prodMk
    ((hw'.mono (show C ⊆ U₂ from fun _ hy => hy.2.1)).prodMk
      (hs'.mono (show C ⊆ U from fun _ hy => hy.2.2)))
  exact ⟨_,C ∩ z ⁻¹' L,inter_mem hC (hz hL),
    hD'.comp (hzc.mono inter_subset_left) (fun _ hy => hy.2)⟩

theorem band_moment_annulus_lip {S V K P : Set E3} {H d k η t : ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ} {χ W : E3 → ℝ} {φ : ℝ → ℝ}
    (hs : embedded_surface S) (ho : IsOpen V) (hsel : FluxTurnSelection S V K H d k P A T)
    (hc : ContDiff ℝ ∞ φ) (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η)
    (hχ : LocallyLipschitzOn S χ) (hw : LocallyLipschitzOn S W)
    (hsub : ∀ x ∈ S, x ∈ closure {y ∈ S | χ y ≠ 0} → x ∈ V ∧ 0 < W x) :
    let s := fluxRadius S P d k
    let f := fun y => χ y * √(W y * bandPsi φ η t (s y))
    let g := fun y => f y * √(bandMomentSlope φ η t (s y))
    LocallyLipschitzOn S f ∧ LocallyLipschitzOn S g := by
  intro s f g
  have hh (p : ℝ → ℝ) (hp : ∀ r : ℝ, 0 < r → ContDiffAt ℝ 1 p r) :
      LocallyLipschitzOn S (fun y => f y * p (s y)) := by
    intro x hx
    by_cases h : x ∈ closure {y ∈ S | χ y ≠ 0}
    · obtain ⟨hv,hw₀⟩ := hsub x hx h
      obtain ⟨hs₀,hsc,U,hU,hs'⟩ := band_moment_annulus_local hs ho hsel x ⟨hx,hv⟩
      let z := fun y => (χ y,W y,s y)
      let D := fun v : ℝ × ℝ × ℝ => v.1 * √(v.2.1 * bandPsi φ η t v.2.2) * p v.2.2
      have hψ : ContDiffAt ℝ 1 (bandPsi φ η t) (s x) :=
        ((band_psi_smooth hc η t).contDiffAt (isOpen_Ioi.mem_nhds hs₀)).of_le (by decide)
      have h₀ : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.2.2) (z x) :=
        contDiffAt_snd.comp _ contDiffAt_snd
      have h₁ : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ => v.2.1) (z x) :=
        contDiffAt_fst.comp _ contDiffAt_snd
      have hne : W x * bandPsi φ η t (s x) ≠ 0 := (mul_pos hw₀ (exp_pos _)).ne'
      have hD : ContDiffAt ℝ 1 D (z x) :=
        (contDiffAt_fst.mul ((h₁.mul (hψ.comp (f := fun v : ℝ × ℝ × ℝ => v.2.2) (z x) h₀)).sqrt hne)).mul
          ((hp _ hs₀).comp (f := fun v : ℝ × ℝ × ℝ => v.2.2) (z x) h₀)
      exact band_moment_annulus_comp (D := D) hx hχ hw hsc hU hs' hD
    let U := S ∩ (closure {y ∈ S | χ y ≠ 0})ᶜ
    have hu : U ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h))
    have hz (y) (hy : y ∈ U) : χ y = 0 := by
      by_contra hn
      exact hy.2 (subset_closure ⟨hy.1,hn⟩)
    refine ⟨0,U,hu,LipschitzOnWith.of_dist_le_mul fun y hy z hz' => ?_⟩
    simp [f,hz _ hy,hz _ hz']
  constructor
  · simpa only [mul_one] using hh (fun _ => 1) (fun _ _ => contDiffAt_const)
  refine hh (fun r => √(bandMomentSlope φ η t r)) ?_
  intro r hr'
  have hb := (half_pos hη).trans_le (band_moment_slope hc hm hl hr hη t r).1
  have hlog : ContDiffAt ℝ 1 log r := Real.contDiffAt_log.mpr hr'.ne'
  have hc' : ContDiff ℝ 1 φ := hc.of_le (by decide)
  have h' : ContDiffAt ℝ 1 (bandMomentSlope φ η t) r :=
    contDiffAt_const.mul (contDiffAt_const.add
      (hc'.contDiffAt.comp r
        (contDiffAt_const.mul (hlog.sub contDiffAt_const))))
  exact h'.sqrt hb.ne'

end RemovableSingularityLean.Weights
