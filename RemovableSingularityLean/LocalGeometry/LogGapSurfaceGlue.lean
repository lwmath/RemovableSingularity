/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceVariation
import RemovableSingularityLean.LocalGeometry.LogGapSurfacePartition

/-!
# Gluing the surface equation over an open cover

§2. Localize the test to a finite family of patches, extending
each piece by zero outside its compact support. Its jet then vanishes at
every ambient point outside its patch. This avoids any measurability
assumption on the entire surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S : Set Space} {d : Space → Space} {F : Space → ℝ × Space →L[ℝ] ℝ}

private theorem gapSurfaceJet_indicator_eq_zero {k : Set Space} {y : Space}
    (hk : IsCompact k) (hy : y ∉ k) (η : Space → ℝ) :
    gapSurfaceJet S d (k.indicator η) y = 0 := by
  have he : k.indicator η =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact indicator_of_notMem hz _
  simp [gapSurfaceJet, gapTangentialGradient, gradientWithin, indicator_of_notMem hy,
    he.fderivWithin_eq_of_nhds]

private theorem gap_surface_extend_integral {O : Set Space} {f : Space → ℝ}
    (ho : IsOpen O) (hz : ∀ y ∉ O, f y = 0)
    (h : IntegrableOn f (S ∩ O) (surfaceMeasure Space) ∧
      (∫ y in S ∩ O, f y ∂surfaceMeasure Space) = 0) :
    IntegrableOn f S (surfaceMeasure Space) ∧ (∫ y in S, f y ∂surfaceMeasure Space) = 0 := by
  unfold IntegrableOn at h
  rw [inter_comm, ← Measure.restrict_restrict ho.measurableSet] at h
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero h.1 hz,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm.trans h.2⟩

/-- A linear surface equation valid on the patches of an open cover holds
for any compactly supported Lipschitz surface test if the jets of its
finite decompositions add almost everywhere. -/
theorem gap_surface_glue {ι : Type*} {O : ι → Set Space}
    (ho : ∀ j, IsOpen (O j)) (hcover : S ⊆ ⋃ j, O j)
    (hlocal : ∀ j (η : Space → ℝ), (∃ L, LipschitzOnWith L η S) →
      ∀ k : Set Space, IsCompact k → k ⊆ S ∩ O j → (∀ y ∈ S, η y ≠ 0 → y ∈ k) →
      IntegrableOn (fun y => F y (gapSurfaceJet S d η y)) (S ∩ O j) (surfaceMeasure Space) ∧
        (∫ y in S ∩ O j, F y (gapSurfaceJet S d η y) ∂surfaceMeasure Space) = 0)
    (hsum : ∀ (u : Finset ι) (η : u → Space → ℝ) (ψ : Space → ℝ),
      (∀ j, ∃ L, LipschitzOnWith L (η j) S) → (∃ K, LipschitzOnWith K ψ S) →
      (∀ y ∈ S, ∑ j, η j y = ψ y) →
      ∀ᵐ y ∂(surfaceMeasure Space).restrict S, ∑ j, gapSurfaceJet S d (η j) y =
        gapSurfaceJet S d ψ y)
    {ψ : Space → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ S)
    (hc : HasCompactSupport (S.domRestrict ψ)) :
    IntegrableOn (fun y => F y (gapSurfaceJet S d ψ y)) S (surfaceMeasure Space) ∧
      (∫ y in S, F y (gapSurfaceJet S d ψ y) ∂surfaceMeasure Space) = 0 := by
  classical
  obtain ⟨u, η, hdecomp, hη⟩ := exists_gap_surface_partition ho hcover hψ hc
  choose k hk hks hsupp using fun j => (hη j).2
  let ξ := fun j => (k j).indicator (η j)
  have he (j) (y) (hy : y ∈ S) : ξ j y = η j y := by
    by_cases h : y ∈ k j
    · exact indicator_of_mem h _
    exact (indicator_of_notMem h _).trans (not_ne_iff.mp (mt (hsupp j y hy) h)).symm
  have hL (j) : ∃ L, LipschitzOnWith L (ξ j) S := by
    obtain ⟨L, h⟩ := (hη j).1
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    rw [he j x hx, he j y hy]
    exact h.dist_le_mul x hx y hy
  have hξ (y) (hy : y ∈ S) : ∑ j, ξ j y = ψ y :=
    (Finset.sum_congr rfl fun j _ => he j y hy).trans (hdecomp y hy)
  let W := fun j y => F y (gapSurfaceJet S d (ξ j) y)
  have hw (j) : IntegrableOn (W j) S (surfaceMeasure Space) ∧
      (∫ y in S, W j y ∂surfaceMeasure Space) = 0 := by
    apply gap_surface_extend_integral (ho j.val)
    · intro y hy
      have h : y ∉ k j := fun h => hy (hks j h).2
      exact (congrArg (F y) (gapSurfaceJet_indicator_eq_zero (hk j) h (η j))).trans (map_zero _)
    · apply hlocal j.val (ξ j) (hL j) (k j) (hk j) (hks j)
      intro y hy hne
      exact hsupp j y hy ((he j y hy).symm.trans_ne hne)
  have heq : (fun y => F y (gapSurfaceJet S d ψ y)) =ᵐ[(surfaceMeasure Space).restrict S]
      (fun y => ∑ j, W j y) := by
    filter_upwards [hsum u ξ ψ hL ⟨K, hψ⟩ hξ] with y hy
    rw [← hy, map_sum]
  have hi : ∀ j ∈ Finset.univ, Integrable (W j) ((surfaceMeasure Space).restrict S) :=
    fun j _ => (hw j).1
  refine ⟨(integrable_finsetSum _ hi).congr heq.symm, (integral_congr_ae heq).trans ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun j _ => (hw j).2

end RemovableSingularityLean.LocalGeometry
