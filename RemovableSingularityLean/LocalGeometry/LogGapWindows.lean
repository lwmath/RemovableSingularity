/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapIsolation

/-!
# Simultaneous localization on the two sheets

§2. Each stationary sheet can have its own stationarity
domain and its own parameter neighborhood. Choose one smaller open
parameter set with compact closure to support tests at both endpoints.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {G : Space × Space → ℝ} {S T Ω Λ : Set Space}

/-- Over distinct centers the two isolating windows can be taken disjoint.
The entire closure of the common test neighborhood fits in both charts. -/
theorem exists_gap_windows {f g : Plane → Space} {x : Plane} {U W : Set Plane}
    (hS : stationary (fun y v => G (y, v)) S Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hΩ : Ω ∈ 𝓝 (f x)) (hΛ : Λ ∈ 𝓝 (g x)) (hne : f x ≠ g x)
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hdf : Function.Injective (fderiv ℝ f x)) (hdg : Function.Injective (fderiv ℝ g x))
    (hfS : ∀ᶠ y in 𝓝 x, f y ∈ S) (hgT : ∀ᶠ y in 𝓝 x, g y ∈ T)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 x) :
    ∃ (D : Set Plane) (V Z : Set Space), IsOpen D ∧ x ∈ D ∧ IsCompact (closure D) ∧
      closure D ⊆ U ∩ W ∧ Disjoint V Z ∧
      IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧
      f '' closure D ⊆ V ∧ S ∩ V ⊆ f '' U ∧
      IsOpen Z ∧ IsCompact (closure Z) ∧ closure Z ⊆ Λ ∧
      g '' closure D ⊆ Z ∧ T ∩ Z ⊆ g '' W := by
  obtain ⟨V, hv, hxv, hcv, hvΩ, hvs⟩ := exists_gap_isolation hS hΩ hf hdf hfS hU
  obtain ⟨Z, hz, hxz, hcz, hzΛ, hzt⟩ := exists_gap_isolation hT hΛ hg hdg hgT hW
  obtain ⟨B, C, hb, hc, hfb, hgc, hbc⟩ := t2_separation hne
  have hn := inter_mem (inter_mem hU hW)
    (inter_mem (hf.continuousAt.preimage_mem_nhds ((hv.inter hb).mem_nhds ⟨hxv, hfb⟩))
      (hg.continuousAt.preimage_mem_nhds ((hz.inter hc).mem_nhds ⟨hxz, hgc⟩)))
  obtain ⟨D, ho, hx, hsub, hk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hn))
  have hd := hsub.trans interior_subset
  have h₁ : closure (V ∩ B) ⊆ closure V := closure_mono inter_subset_left
  have h₂ : closure (Z ∩ C) ⊆ closure Z := closure_mono inter_subset_left
  exact ⟨D, V ∩ B, Z ∩ C, ho, singleton_subset_iff.mp hx, hk, fun _ hy => (hd hy).1,
    hbc.mono inter_subset_right inter_subset_right, hv.inter hb,
    hcv.of_isClosed_subset isClosed_closure h₁, h₁.trans hvΩ,
    image_subset_iff.mpr (fun _ hy => (hd hy).2.1),
    fun _ hy => hvs ⟨hy.1, hy.2.1⟩, hz.inter hc,
    hcz.of_isClosed_subset isClosed_closure h₂, h₂.trans hzΛ,
    image_subset_iff.mpr (fun _ hy => (hd hy).2.2),
    fun _ hy => hzt ⟨hy.1, hy.2.1⟩⟩

end RemovableSingularityLean.LocalGeometry
