/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapWindows
public import RemovableSingularityLean.LocalGeometry.LogGapNonzero
import RemovableSingularityLean.LocalGeometry.LogGapMetric

/-!
# Isolating a base sheet and its positive normal graph

§2. Each parameter domain may first be reduced to the one
needed for extending the corresponding variations. The two ambient
windows then have a common, relatively compact parameter neighborhood.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {h : Plane → ℝ}

variable {G : Space × Space → ℝ} {S T Ω Λ : Set Space}

private theorem gap_injective_near {f : Plane → Space} {x : Plane}
    (hf : ContDiffAt ℝ 1 f x) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ D ∈ 𝓝 x, InjOn f D := by
  obtain ⟨D, ho, hx, hc⟩ := gap_metric_comparison hf hi one_lt_two
  refine ⟨D, ho.mem_nhds hx, ?_⟩
  intro y hy z hz he
  have H := (hc y hy z hz).2
  rw [he, dist_self, mul_zero] at H
  exact hi (dist_le_zero.mp H)

/-- The graph and the base each parametrize all of the corresponding
sheet inside the window. Both maps are injective on the common patch. -/
theorem exists_gap_sheet_windows {x : Plane} {U W : Set Plane}
    (hS : stationary (fun y v => G (y, v)) S Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hΩ : Ω ∈ 𝓝 (X x)) (hΛ : Λ ∈ 𝓝 (X x + h x • n x))
    (hX : ContDiffAt ℝ 1 X x) (hn : ContDiffAt ℝ 1 n x) (hh : ContDiffAt ℝ 1 h x)
    (hunit : ‖n x‖ = 1) (hi : ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x)
    (hdn : HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hbase : ∀ᶠ y in 𝓝 x, X y ∈ S)
    (hgraph : ∀ᶠ y in 𝓝 x, X y + h y • n y ∈ T)
    (hpos : 0 < h x)
    (hsmall : h x * ‖(Matrix.toEuclideanLin (A x)).toContinuousLinearMap‖ ≤ 1 / 2)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 x) :
    let Y := fun y => X y + h y • n y
    ∃ (D : Set Plane) (V Z : Set Space), IsOpen D ∧ x ∈ D ∧ IsCompact (closure D) ∧
      closure D ⊆ U ∩ W ∧ InjOn X (closure D) ∧ InjOn Y (closure D) ∧ Disjoint V Z ∧
      IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧
      X '' closure D ⊆ V ∧ S ∩ V ⊆ X '' U ∧
      IsOpen Z ∧ IsCompact (closure Z) ∧ closure Z ⊆ Λ ∧
      Y '' closure D ⊆ Z ∧ T ∩ Z ⊆ Y '' W := by
  intro Y
  have hf : ContDiffAt ℝ 1 Y x := hX.add (hh.smul hn)
  have hdf : Function.Injective (fderiv ℝ X x) := by
    rw [hdX.fderiv]
    exact (i x).injective.comp (e x).injective
  have hdg := (gap_jet_nonzero (i := i) (e := e) (A := A) hX hn hh hunit hi
    hdX hdn hpos.le hsmall).1
  have hne : X x ≠ Y x := by
    have H : h x • n x ≠ 0 := smul_ne_zero hpos.ne'
      (norm_ne_zero_iff.mp (hunit ▸ one_ne_zero))
    exact fun h => H (add_left_cancel ((add_zero (X x)).trans h).symm)
  obtain ⟨B, hb, hiB⟩ := gap_injective_near hX hdf
  obtain ⟨C, hc, hiC⟩ := gap_injective_near hf hdg
  obtain ⟨D, V, Z, hd, hx, hk, hsub, hdis, hv, hkv, hvΩ, hfV, hvs, hz, hkz, hzΛ, hgZ, hzt⟩ :=
    exists_gap_windows hS hT hΩ hΛ hne hX hf hdf hdg hbase hgraph
      (inter_mem hU hb) (inter_mem hW hc)
  exact ⟨D, V, Z, hd, hx, hk, fun _ hy => ⟨(hsub hy).1.1, (hsub hy).2.1⟩,
    hiB.mono (fun _ hy => (hsub hy).1.2), hiC.mono (fun _ hy => (hsub hy).2.2),
    hdis, hv, hkv, hvΩ, hfV, hvs.trans (image_mono inter_subset_left),
    hz, hkz, hzΛ, hgZ, hzt.trans (image_mono inter_subset_left)⟩

end RemovableSingularityLean.LocalGeometry
