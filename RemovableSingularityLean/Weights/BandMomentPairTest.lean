/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSupport

/-!
# Compactly supported test on the counting domain

§7. Restrict the flux test to a set containing
the closure of the nonzero locus.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric
open scoped NNReal

theorem band_moment_pair_test {S U V K D : Set E3} {d : ℝ} {f : E3 → ℝ}
    (hp : proper_in S U) (hK : IsCompact K) (hKU : K ⊆ U) (hd : 0 < d)
    (hm : ∀ x ∈ S ∩ V, closedBall x d ⊆ K) (hf : LocallyLipschitzOn S f)
    (hmargin : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hD : D ⊆ S) (hsub : closure {x ∈ S | f x ≠ 0} ⊆ D) :
    (∃ L, LipschitzOnWith L f D) ∧ HasCompactSupport (D.domRestrict f) := by
  obtain ⟨⟨L, hL⟩, hc, _⟩ :=
    IntrinsicFlux.flux_support hp hK hKU hd hm hf hmargin
  have hk : IsCompact ((Subtype.val : D → E3) ⁻¹' closure {x ∈ S | f x ≠ 0}) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_val]
    rw [inter_eq_right.mpr hsub]
    exact IntrinsicFlux.flux_support_compact hc
  have hcD : HasCompactSupport (D.domRestrict f) := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    exact subset_closure ⟨hD x.property, hx⟩
  exact ⟨⟨L,hL.mono hD⟩,hcD⟩

end RemovableSingularityLean.Weights
