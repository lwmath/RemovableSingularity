/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRevAbsorb
import RemovableSingularityLean.OneSidedCurvature.TubeRevLeft
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# Summing the large-tilt bound across height scales

§4. A fixed positive height shift yields a finite
truncation. All coefficients are independent of that truncation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

theorem tube_rev_bands {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    ∃ δ ε : ℝ, δ ∈ Ioc (0 : ℝ) 1 ∧ 0 < ε ∧
    ∀ {S U V₁ V₂ : Set E3} {H f D : E3 → ℝ} {c ℓ τ η : ℝ},
      let J := fun y => H y ^ (-p) * (f y / H y) ^ (2 + η) + H y ^ (-(p + η)) * D y ^ 2
      embedded_surface S → IsOpen V₁ → IsOpen V₂ → V₁ ⊆ V₂ → V₂ ⊆ U →
      c ∈ Ioc (0 : ℝ) 1 → ℓ ∈ Ioc (0 : ℝ) 1 → 0 < τ → η ∈ Ioo (0 : ℝ) 1 →
      (∀ x ∈ S, τ ≤ H x) → (∀ x ∈ S, f x ∈ Icc (0 : ℝ) 1) →
      ContinuousOn H S → ContinuousOn f S → Measurable (S.domRestrict D) →
      (∀ t ∈ Ioc (0 : ℝ) (c * ℓ),
        (∫⁻ y in {y ∈ S ∩ V₁ | H y < 2 * t ∧ δ ≤ f y}, E (f y ^ 2 / t ^ 2) ∂μ) ≤
          E ε * ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ) →
      (∫⁻ y in S ∩ V₁, E (H y ^ (-(p + η) - 2) * f y ^ 4) ∂μ) ≤
        E θ * (∫⁻ y in S ∩ V₂, E (J y) ∂μ) +
        E (1 / c ^ 3 / ℓ ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨C,hC,hsum⟩ := tube_rev_right hp
  obtain ⟨δ,ε,hδ,hε,habs⟩ := tube_rev_absorb (p := p) hC hθ
  refine ⟨δ,ε,hδ,hε,?_⟩
  intro S U V₁ V₂ H f D c ℓ τ η J hs ho₁ ho₂ h₁₂ hv hc hℓ hτ hη' hbound hf' hch hDtilt hd hone
  have hc' := hc.1
  let t := fun j : ℕ => c * ℓ / 2 ^ j
  have ha := mul_pos hc' hℓ.1
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (c * ℓ / τ) (one_lt_two : (1 : ℝ) < 2)
  have htN : t N ≤ τ := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mpr
    ((div_le_iff₀' hτ).mp hN.le)
  have ht (j) : t j ∈ Ioc (0 : ℝ) (c * ℓ) :=
    ⟨div_pos ha (by positivity),div_le_self ha.le (one_le_pow₀ one_le_two)⟩
  have h₁ := (measurableSet_gap_surface hs).inter ho₁.measurableSet
  have h₂ := (measurableSet_gap_surface hs).inter ho₂.measurableSet
  have hsub : S ∩ V₁ ⊆ S ∩ V₂ := inter_subset_inter_right _ h₁₂
  have hH (x) (hx : x ∈ S) : 0 < H x := hτ.trans_le (hbound x hx)
  have hD : Measurable ((S ∩ V₂).domRestrict D) := by
    have hg : Continuous (fun x : ↥(S ∩ V₂) => (⟨x.val,x.property.1⟩ : S)) :=
      continuous_subtype_val.subtype_mk _
    exact hd.comp hg.measurable
  have hleft := tube_rev_left (H := H) (f := f) (N := N) h₁ hp hη' hδ hc hℓ (fun x hx => hH x hx.1)
    (fun x hx => hf' x hx.1) (fun x hx => htN.trans (hbound x hx.1))
    (hch.mono inter_subset_left) (hDtilt.mono inter_subset_left)
  have hright := hsum (H := H) (f := f) (D := D) h₂ ha hη' (fun x hx => hH x hx.1) (fun x hx => (hf' x hx.1).1)
    (hch.mono inter_subset_left) (hDtilt.mono inter_subset_left) hD N
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set
    (show S ∩ V₁ ⊆ S ∩ U from hsub.trans (inter_subset_inter_right S hv))) _))
  refine habs (N := N) (b := fun j => E (t j ^ (-(p + η))))
    (u := fun j => ∫⁻ y in {y ∈ S ∩ V₁ | H y < 2 * t j ∧ δ ≤ f y}, E (f y ^ 2 / t j ^ 2) ∂μ)
    (w := fun j => ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D (t j) η y ∂μ)
    ?_ hleft ?_ hright
  · refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' h₁ fun y hy => ENNReal.ofReal_le_ofReal ?_
    exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (hH y hy.1).le _) (sq_nonneg _))
  exact fun j _ => hone _ (ht j)


end RemovableSingularityLean.OneSidedCurvature
