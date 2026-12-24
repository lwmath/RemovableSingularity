/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCComposeBase
import RemovableSingularityLean.Foundations.Flow

/-!
# Localizing a composition of two C¹ flows

§2. The two flow differentials compose continuously
in time and space. Both maps fix points outside the union of the
supports, and restriction to the variation window commutes with
taking the image under their composition.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {Y Z : E3 → E3} {Φ Ψ : ℝ → E3 → E3} {δ : ℝ} {S W : Set E3}

/-- Joint continuity of the composed position and spatial differential. -/
theorem nc_compose_jet (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z)
    (hky : HasCompactSupport Y) (hkz : HasCompactSupport Z)
    (hδ : 0 < δ) (h₀ : Φ 0 = id) (h₀' : Ψ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hg : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t x) Z (Ioo (-δ) δ)) :
    let A := fun t => Φ t ∘ Ψ t
    (∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (A t)) ∧
    ContinuousOn (fun p : ℝ × E3 => (A p.1 p.2, fderiv ℝ (A p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ) := by
  intro A
  obtain ⟨hφ,hΦ⟩ := nc_flow_jet hY hky hδ h₀ hf
  obtain ⟨hψ,hΨ⟩ := nc_flow_jet hZ hkz hδ h₀' hg
  have hc := hΦ.comp (continuousOn_fst.prodMk hΨ.fst)
    (fun p hp => ⟨hp.1,mem_univ _⟩)
  refine ⟨fun t ht => (hφ t ht).comp (hψ t ht),hc.fst.prodMk ?_⟩
  apply (hc.snd.clm_comp hΨ.snd).congr
  intro p hp
  exact fderiv_comp _ ((hφ p.1 hp.1).differentiable one_ne_zero _)
    ((hψ p.1 hp.1).differentiable one_ne_zero _)

/-- Support of the displacement, injectivity, and the window identity
for a single flow. -/
theorem nc_flow_support (hY : ContDiff ℝ 1 Y) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hy : tsupport Y ⊆ W) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
    tsupport (Φ t - id) ⊆ W ∧ Function.Injective (Φ t) ∧
      (Φ t '' S) ∩ W = Φ t '' (S ∩ W) := by
  have hY' := contMDiff_vectorSpace_iff_contDiff.mpr hY
  refine ⟨(closure_mono ?_).trans hy,variation_flow_injective hY' h₀ hf ht,
    variation_flow_inter hY' h₀ hf hy ht⟩
  intro x hx hz
  exact hx (sub_eq_zero.mpr (variation_flow_fixed hY' h₀ hf hz ht))

/-- The window and support properties are preserved by composition. -/
theorem nc_compose_support (hY : ContDiff ℝ 1 Y) (hZ : ContDiff ℝ 1 Z)
    (h₀ : Φ 0 = id) (h₀' : Ψ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ))
    (hg : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t x) Z (Ioo (-δ) δ))
    (hy : tsupport Y ⊆ W) (hz : tsupport Z ⊆ W) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
    tsupport ((Φ t ∘ Ψ t) - id) ⊆ W ∧ Function.Injective (Φ t ∘ Ψ t) ∧
      ((Φ t ∘ Ψ t) '' S) ∩ W = (Φ t ∘ Ψ t) '' (S ∩ W) := by
  obtain ⟨hp,hφ,hΦ⟩ := nc_flow_support (S := Ψ t '' S) hY h₀ hf hy t ht
  obtain ⟨hq,hψ,hΨ⟩ := nc_flow_support (S := S) hZ h₀' hg hz t ht
  refine ⟨?_,hφ.comp hψ,?_⟩
  · have hs : Function.support ((Φ t ∘ Ψ t) - id) ⊆
        Function.support (Φ t - id) ∪ Function.support (Ψ t - id) := by
      intro x hx
      by_cases h : Ψ t x = x
      · left
        change Φ t x - x ≠ 0
        change Φ t (Ψ t x) - x ≠ 0 at hx
        rwa [h] at hx
      · exact Or.inr (sub_ne_zero.mpr h)
    exact (closure_mono hs).trans (by rw [closure_union]; exact union_subset hp hq)
  · rw [hΨ, image_image, image_image] at hΦ
    exact hΦ

end RemovableSingularityLean.LocalGeometry
