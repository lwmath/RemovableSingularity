/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPreInjective
public import RemovableSingularityLean.OneSidedCurvature.MassCutNull
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith

/-!
# The domain of minimizing parameters in a polar family

§2 and §4. Select rays by equality with intrinsic distance.
The selected domain is σ-compact by continuity of distance, and every
proper initial segment is retained after removing last points.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal

local notation "Q" => ℝ × ℝ

variable {S U : Set E3} {P : Q → E3} {z : E3} {A : Set Q}

@[expose] def massMinParams (S : Set E3) (z : E3) (P : Q → E3) (A : Set Q) : Set Q :=
  {q ∈ A | intrinsicEDist S z (P q) = ENNReal.ofReal q.1}

theorem mass_params_sigma (hs : embedded_surface S) (hA : IsSigmaCompact A)
    (hm : MapsTo P A S) (hc : ContinuousOn P A) :
    IsSigmaCompact (massMinParams S z P A) := by
  let f := fun q : Q => (intrinsicEDist S z (P q), ENNReal.ofReal q.1)
  have hf : ContinuousOn f A :=
    ((mass_distance_continuous hs z).comp hc hm).prodMk
      (ENNReal.continuous_ofReal.comp continuous_fst).continuousOn
  obtain ⟨K,hK,he⟩ := hA
  refine ⟨fun n => K n ∩ f ⁻¹' diagonal ℝ≥0∞,fun n => ?_,?_⟩
  · have hsub : K n ⊆ A := (subset_iUnion K n).trans he.le
    exact (hK n).of_isClosed_subset
      ((hf.mono hsub).preimage_isClosed_of_isClosed (hK n).isClosed isClosed_diagonal)
      inter_subset_left
  · rw [← iUnion_inter,he]
    rfl

theorem mass_params_section {θ R : ℝ} (hR : (R,θ) ∈ massMinParams S z P A)
    (hseg : ∀ s ∈ Ioc 0 R, (s,θ) ∈ A)
    (h0 : P (0,θ) = z)
    (hm : MapsTo (fun s => P (s,θ)) (Icc 0 R) S)
    (hl : LipschitzOnWith 1 (fun s => P (s,θ)) (Icc 0 R)) :
    let γ := fun s => P (s,θ)
    let δ := intrinsicEDist S
    (∀ s ∈ Ioo 0 R, (s,θ) ∈ massBeforeCut (massMinParams S z P A)) ∧
    ∀ s ∈ Icc 0 R, γ s ∈ S ∧ δ z (γ s) = ENNReal.ofReal s ∧
      δ z (γ R) = δ z (γ s) + δ (γ s) (γ R) := by
  intro γ δ
  have he : δ z (γ R) = ENNReal.ofReal R := hR.2
  have hd : δ (γ 0) (γ R) = ENNReal.ofReal R := by rw [show γ 0 = z from h0,he]
  have hpre (s) (hs : s ∈ Icc 0 R) : δ z (γ s) = ENNReal.ofReal s := by
    have h := intrinsicEDist_interval_eq hm hl hd le_rfl hs.1 hs.2
    rw [sub_zero, h0] at h
    exact h
  refine ⟨fun s hs => ⟨⟨hseg s (Ioo_subset_Ioc_self hs),hpre s (Ioo_subset_Icc_self hs)⟩,
    R,hs.2,hR⟩,fun s hs => ⟨hm hs,hpre s hs,?_⟩⟩
  have hsub : δ (γ s) (γ R) = ENNReal.ofReal (R - s) :=
    intrinsicEDist_interval_eq hm hl hd hs.1 hs.2 le_rfl
  rw [he,hpre s hs,hsub,← ENNReal.ofReal_add hs.1 (sub_nonneg.mpr hs.2),add_sub_cancel]

end RemovableSingularityLean.OneSidedCurvature
