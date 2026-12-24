/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceEnergy
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceGlue

/-!
# Summing the weak equation on the positive locus

Use only the original cutoff in the pointwise absorption inequality.
A finite partition of the quotient test supplies the vanishing weak
integral. Relative compact support gives integrability on the surface
even if its total area is infinite.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S : Set Space} {d : Space → Space} {φ : Space → ℝ} {K : ℝ≥0}
  {ι : Type*} {O : ι → Set Space} {G : Space × Space → ℝ} {m L : ℝ}

local notation "μ" => surfaceMeasure Space

/-- On a compactly supported test the two locally integrable densities
are integrable on the full positive locus. -/
theorem integrableOn_gap_surface_of_cover
    (hs : MeasurableSet S) (ho : ∀ j, IsOpen (O j)) (hcov : S ⊆ ⋃ j, O j)
    (hc : HasCompactSupport (S.domRestrict φ))
    (hI : ∀ j, IntegrableOn (gapLogEnergy S d φ) (S ∩ O j) μ ∧
      IntegrableOn (gapCutoffEnergy S d φ) (S ∩ O j) μ) :
    IntegrableOn (gapLogEnergy S d φ) S μ ∧ IntegrableOn (gapCutoffEnergy S d φ) S μ := by
  let k := Subtype.val '' tsupport (S.domRestrict φ)
  have hk : IsCompact k := hc.isCompact.image continuous_subtype_val
  have hks : k ⊆ S := Subtype.coe_image_subset _ _
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover O ho (hks.trans hcov)
  have hs' : k ⊆ ⋃ j ∈ u, S ∩ O j := by
    intro x hx
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hu hx)
    exact mem_iUnion₂.mpr ⟨j, hj, hks hx, hj'⟩
  have hz (x) (hx : x ∈ S \ k) : φ x = 0 := by
    by_contra hn
    exact hx.2 ⟨⟨x, hx.1⟩, subset_closure (show (⟨x, hx.1⟩ : S) ∈
      Function.support (S.domRestrict φ) from hn), rfl⟩
  constructor
  · have H : IntegrableOn (gapLogEnergy S d φ) (⋃ j ∈ u, S ∩ O j) μ :=
      integrableOn_finset_iUnion.mpr fun j _ => (hI j).1
    refine (H.mono_set hs').of_forall_sdiff_eq_zero hs ?_
    intro x hx
    simp [gapLogEnergy, hz x hx]
  · have H : IntegrableOn (gapCutoffEnergy S d φ) (⋃ j ∈ u, S ∩ O j) μ :=
      integrableOn_finset_iUnion.mpr fun j _ => (hI j).2
    refine (H.mono_set hs').of_forall_sdiff_eq_zero hs ?_
    intro x hx
    have he : φ =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hk.isClosed.isOpen_compl.mem_nhds hx.2)] with y hy hyk
      exact hz y ⟨hy, hyk⟩
    simp [gapCutoffEnergy, gapTangentialGradient, gradientWithin,
      he.fderivWithin_eq_of_mem hx.1, hz x hx]

/-- Integrate the pointwise bound once the surface weak equation has
been assembled. -/
theorem gap_surface_absorption (hm : 0 < m)
    (hI : IntegrableOn (gapLogEnergy S d φ) S μ ∧ IntegrableOn (gapCutoffEnergy S d φ) S μ)
    (hW : let V := fun y => gapSurfaceVariation G S d y (gapSurfaceJet S d (gapQuotient d φ) y)
      IntegrableOn V S μ ∧ (∫ y in S, V y ∂μ) = 0)
    (ha : ∀ᵐ y ∂(surfaceMeasure Space).restrict S,
      gapSurfaceVariation G S d y (gapSurfaceJet S d (gapQuotient d φ) y) +
        m / 2 * gapLogEnergy S d φ y ≤
        max (2 * L + 1) (2 * L ^ 2 + L) * gapCutoffEnergy S d φ y) :
    (∫ y in S, gapLogEnergy S d φ y ∂μ) ≤
      max (2 * L + 1) (2 * L ^ 2 + L) / (m / 2) * ∫ y in S, gapCutoffEnergy S d φ y ∂μ := by
  obtain ⟨hv, hv0⟩ := hW
  have H := integral_mono_ae (hv.add (hI.1.const_mul (m / 2)))
    (hI.2.const_mul (max (2 * L + 1) (2 * L ^ 2 + L))) ha
  simp only [Pi.add_apply] at H
  rw [integral_add hv (hI.1.const_mul _), hv0, zero_add, integral_const_mul,
    integral_const_mul] at H
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hm), mul_comm _ (m / 2)]
  exact H

end RemovableSingularityLean.LocalGeometry
