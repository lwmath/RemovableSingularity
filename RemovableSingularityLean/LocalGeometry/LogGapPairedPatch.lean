/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSheetWindows
public import RemovableSingularityLean.LocalGeometry.LogGapRegularPatch

/-!
# The two first variations on a common patch

§2 of `gaplemma`. The two fields can use different neighborhoods
and time intervals. The parameter set, measure, test and frame agree.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {h : Plane → ℝ}

variable {G : Space × Space → ℝ} {S T Ω Λ : Set Space}

/-- Local weak equations at the graph height and zero. The open test
neighborhood is chosen before the test and works for both equations. -/
theorem exists_gap_paired_patch {x : Plane}
    (hS : stationary (fun y v => G (y, v)) S Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : IsOpen s) (hX : ContDiffOn ℝ 1 X s) (hn : ContDiffOn ℝ 1 n s)
    (hh : ContDiffOn ℝ 1 h s)
    (hunit : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hframe : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s)
    (hbase : MapsTo X s S) (hgraph : MapsTo (fun x => X x + h x • n x) s T)
    (hpos : ∀ x ∈ s, 0 < h x)
    (hsmall : ∀ x ∈ s, h x * ‖(Matrix.toEuclideanLin (A x)).toContinuousLinearMap‖ ≤ 1 / 2)
    (hregS : ∀ x ∈ s, ∀ v : Space, v ≠ 0 → ContDiffAt ℝ 1 G (X x, v))
    (hregT : ∀ x ∈ s, ∀ v : Space, v ≠ 0 → ContDiffAt ℝ 1 G (X x + h x • n x, v))
    (hx : x ∈ s) (hΩ : Ω ∈ 𝓝 (X x)) (hΛ : Λ ∈ 𝓝 (X x + h x • n x)) :
    let R := fun x => gapRaise (e x).symm
    let L := gapFrameDensity G X n i A
    ∃ D : Set Plane, IsOpen D ∧ x ∈ D ∧ D ⊆ s ∧
      ∀ ψ : Plane → ℝ, ContDiffOn ℝ 1 ψ s → tsupport ψ ⊆ D →
      (IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) ψ) s (gapParamArea X) ∧
        (∫ y in s, gapEulerIntegrand R L (gapTestJet R h) ψ y ∂gapParamArea X) = 0) ∧
      (IntegrableOn (gapEulerIntegrand R L 0 ψ) s (gapParamArea X) ∧
        (∫ y in s, gapEulerIntegrand R L 0 ψ y ∂gapParamArea X) = 0) := by
  intro R L
  have hz : (fun y => X y + (0 : Plane → ℝ) y • n y) = X := by
    funext y
    simp
  obtain ⟨U, hu, hxu, hus, H₀⟩ :=
    exists_gap_regular_patch (h := 0) hS hG hs hX hn contDiffOn_const hunit hi
      hdX hdn hframe he hA (hz.symm ▸ hbase)
      (by simpa only [Pi.zero_apply, zero_smul, add_zero] using hregS)
      (fun _ _ => le_rfl) (by simp) hx
  obtain ⟨W, hw, hxw, _, H₁⟩ :=
    exists_gap_regular_patch hT hG hs hX hn hh hunit hi hdX hdn hframe he hA hgraph
      hregT (fun y hy => (hpos y hy).le) hsmall hx
  have hx' := hs.mem_nhds hx
  obtain ⟨D, V, Z, hd, hxd, hk, hsub, _, _, _, hv, hkv, hvΩ, hfV, hvs, hz', hkz, hzΛ,
      hgZ, hzt⟩ := exists_gap_sheet_windows (i := i) (e := e) (A := A) hS hT hΩ hΛ
    (hX.contDiffAt hx') (hn.contDiffAt hx') (hh.contDiffAt hx') (hunit x hx) (hi x hx)
    (hdX x hx) (hdn x hx) ((hs.eventually_mem hx).mono fun _ hy => hbase hy)
    ((hs.eventually_mem hx).mono fun _ hy => hgraph hy) (hpos x hx) (hsmall x hx)
    (hu.mem_nhds hxu) (hw.mem_nhds hxw)
  have hku := hsub.trans inter_subset_left
  refine ⟨D, hd, hxd, subset_closure.trans (hku.trans hus), ?_⟩
  intro ψ hψ ht
  have htk := ht.trans subset_closure
  refine ⟨H₁ _ Z ψ hk (hsub.trans inter_subset_right) hz' hkz hzΛ hgZ hzt hψ htk, ?_⟩
  have hj : gapTestJet R 0 = 0 := by
    funext y
    simp only [gapTestJet, Pi.zero_apply, fderiv_zero, map_zero]
    rfl
  rw [← hj]
  exact H₀ _ V ψ hk hku hv hkv hvΩ (by rw [hz]; exact hfV)
    (by rw [hz]; exact hvs) hψ htk

end RemovableSingularityLean.LocalGeometry
