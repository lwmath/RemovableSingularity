/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
public import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Gluing the logarithmic gradient, angular flux and divergence

§4. Choose representatives on a countable subcover before
choosing a test. Compare with each fixed chart, then use a finite
subcover only for the estimates on a compact support.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter LocalGeometry
open scoped RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

variable {ι : Type*}

variable {S : Set E3} {F : E3 → E3 → ℝ}

theorem higher_match_fields (A : ι → HigherFluxChart F S) (f : ι → E3 → ℝ)
    (hs : embedded_surface S)
    (hc : ∀ i j, ∀ᵐ z ∂(μ).restrict ((S ∩ (A i).O) ∩ (S ∩ (A j).O)),
      (A i).L z = (A j).L z ∧ (A i).Y z = (A j).Y z ∧ f i z = f j z) :
    ∃ (l y : E3 → E3) (g : E3 → ℝ), ∀ i, ∀ᵐ z ∂(μ).restrict (S ∩ (A i).O),
      l z = (A i).L z ∧ y z = (A i).Y z ∧ g z = f i z := by
  classical
  let O := fun i => (A i).O
  have ho (i) : IsOpen (O i) := isOpen_interior
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable O ho
  have : Countable T := ht.to_subtype
  let W := ⋃ i, O i
  have hcov (z : W) : ∃ i : T, z.val ∈ O i.val := by
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (show z.val ∈ ⋃ i ∈ T, O i by rw [he]; exact z.property)
    exact ⟨⟨i,hi⟩,hz⟩
  choose j hj using hcov
  let l := fun z => if h : z ∈ W then (A (j ⟨z,h⟩).val).L z else 0
  let y := fun z => if h : z ∈ W then (A (j ⟨z,h⟩).val).Y z else 0
  let g := fun z => if h : z ∈ W then f (j ⟨z,h⟩).val z else 0
  refine ⟨l,y,g,?_⟩
  intro i
  have hm (i) : MeasurableSet (S ∩ (A i).O) :=
    (measurableSet_gap_surface hs).inter (ho i).measurableSet
  rw [ae_restrict_iff' (hm i)]
  filter_upwards [ae_all_iff.mpr (fun k : T =>
    (ae_restrict_iff' ((hm k.val).inter (hm i))).mp (hc k.val i))] with z hz hzi
  have hw : z ∈ W := mem_iUnion.mpr ⟨i,hzi.2⟩
  simp only [l,y,g,dite_eq_left hw]
  exact hz (j ⟨z,hw⟩) ⟨⟨hzi.1,hj ⟨z,hw⟩⟩,hzi⟩

private theorem higher_finite_memLp (A : ι → Set E3) (u : Finset ι) {l : E3 → E3}
    (h : ∀ i ∈ u, MemLp l 2 ((μ).restrict (A i))) :
    MemLp l 2 ((μ).restrict (⋃ i ∈ u, A i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert j u _ ih =>
    rw [Finset.set_biUnion_insert]
    have hu := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ((h j (Finset.mem_insert_self _ _)).add_measure hu).mono_measure
      (Measure.restrict_union_le _ _)

theorem higher_compact_fields (A : ι → HigherFluxChart F S) {L Y : E3 → E3}
    {f V : E3 → ℝ} {K : Set E3} {c C : ℝ} (hk : IsCompact K) (hKS : K ⊆ S)
    (hcover : K ⊆ ⋃ i, (A i).O)
    (hloc : ∀ i, let M := S ∩ (A i).O
      MemLp L 2 ((μ).restrict M) ∧ MemLp Y 2 ((μ).restrict M) ∧ IntegrableOn f M μ ∧
      ∀ᵐ z ∂(μ).restrict M, 1 ≤ V z ∧ c * ‖L z‖ ^ 2 - C * V z ^ 2 ≤ ⟪Y z,L z⟫ ∧
        ‖Y z‖ ≤ C * (‖L z‖ + V z) ∧ -C * V z ^ 2 ≤ f z) :
    μ K < ⊤ ∧ MemLp L 2 ((μ).restrict K) ∧ MemLp Y 2 ((μ).restrict K) ∧ IntegrableOn f K μ ∧
    ∀ᵐ z ∂(μ).restrict K, 1 ≤ V z ∧ c * ‖L z‖ ^ 2 - C * V z ^ 2 ≤ ⟪Y z,L z⟫ ∧
      ‖Y z‖ ≤ C * (‖L z‖ + V z) ∧ -C * V z ^ 2 ≤ f z := by
  obtain ⟨u,hu⟩ := hk.elim_finite_subcover (fun i => (A i).O) (fun _ => isOpen_interior) hcover
  let D := fun i => S ∩ (A i).O
  let M := ⋃ i ∈ u, D i
  have hsub : K ⊆ M := by
    intro x hx
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (hu hx)
    exact mem_iUnion₂.mpr ⟨i,hi,hKS hx,hz⟩
  have hfinite : IntegrableOn (fun _ => (1 : ℝ)) M μ := by
    refine integrableOn_finset_iUnion.mpr fun i _ => ?_
    unfold D
    rw [(A i).image]
    have hc (z) (hz : z ∈ Metric.ball 0 (A i).R) := ((A i).graph z hz).1
    have hq (z) (hz : z ∈ Metric.ball 0 (A i).R) := ((A i).graph z hz).2.2.2.2.2.1
    exact (higher_integrable_image_iff (A i).hrR hc hq _).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hl := higher_finite_memLp D u fun i _ => (hloc i).1
  have hy := higher_finite_memLp D u fun i _ => (hloc i).2.1
  have hg : IntegrableOn f M μ := integrableOn_finset_iUnion.mpr fun i _ => (hloc i).2.2.1
  have hμ := Measure.restrict_mono_set μ hsub
  refine ⟨?_,hl.mono_measure hμ,hy.mono_measure hμ,hg.mono_set hsub,?_⟩
  · simpa [integrableOn_const_iff] using hfinite.mono_set hsub
  · exact ((ae_restrict_biUnion_finset_iff D u _).mpr fun i _ =>
      (hloc i).2.2.2).filter_mono (ae_mono hμ)

end RemovableSingularityLean.OneSidedCurvature
