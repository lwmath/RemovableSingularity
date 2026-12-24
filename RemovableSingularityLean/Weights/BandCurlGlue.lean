/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOverlap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A measurable representative of the absolute weak curl

§7. Only the absolute values are identified on
overlaps. Each signed density is tested with its own local normal.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

variable {S I : Set E3} {V : E3 → E3}

theorem band_curl_glue (hs : embedded_surface S) (hI : I ⊆ S) (B : E3 → ℝ)
    (h : ∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (f : E3 → ℝ), IsOpen O ∧ c ∈ O ∧
      S ∩ O ⊆ I ∧ (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
        (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
      IntegrableOn f (S ∩ O) μ ∧ higherLocalTest S O 1 f 0 (bandCurlFlux n V) 0 ∧
      ∀ᵐ x ∂(μ).restrict (S ∩ O), |‖x‖^2 * f x| ≤ B x) :
    ∃ D : E3 → ℝ, Measurable D ∧ (∀ x, 0 ≤ D x) ∧ LocallyIntegrableOn D I μ ∧
      (∀ᵐ x ∂(μ).restrict I, ‖x‖^2 * D x ≤ B x) ∧
      ∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (f : E3 → ℝ), IsOpen O ∧ c ∈ O ∧
        S ∩ O ⊆ I ∧ (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
          (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
        IntegrableOn f (S ∩ O) μ ∧ higherLocalTest S O 1 f 0 (bandCurlFlux n V) 0 ∧
        ∀ᵐ x ∂(μ).restrict (S ∩ O), D x = |f x| := by
  classical
  choose n O f ho hc hsub hn hi ht hb using fun c : I => h c c.property
  have he (j k) : ∀ᵐ z ∂(μ).restrict ((S ∩ O j) ∩ (S ∩ O k)), |f j z| = |f k z| := by
    have hu : (S ∩ O j) ∩ (S ∩ O k) ⊆ S ∩ (O j ∩ O k) :=
      fun _ hz => ⟨hz.1.1,hz.1.2,hz.2.2⟩
    exact ae_restrict_of_ae_restrict_of_subset hu (band_curl_overlap hs ((ho j).inter (ho k))
      (fun x hx => hn j x ⟨hx.1,hx.2.1⟩) (fun x hx => hn k x ⟨hx.1,hx.2.2⟩)
      ((hi j).mono_set (inter_subset_inter (Subset.refl _) inter_subset_left))
      ((hi k).mono_set (inter_subset_inter (Subset.refl _) inter_subset_right))
      ((ht j).mono inter_subset_left) ((ht k).mono inter_subset_right))
  obtain ⟨T,ht',he'⟩ := TopologicalSpace.isOpen_iUnion_countable O ho
  have : Countable T := ht'.to_subtype
  let W := ⋃ j, O j
  have hcov (z : W) : ∃ j : T, z.val ∈ O j.val := by
    obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp (show z.val ∈ ⋃ j ∈ T, O j by rw [he']; exact z.property)
    exact ⟨⟨j,hj⟩,hz⟩
  choose j hj using hcov
  let d := fun z => if h : z ∈ W then |f (j ⟨z,h⟩).val z| else 0
  have hd (k) : ∀ᵐ z ∂(μ).restrict (S ∩ O k), d z = |f k z| := by
    have hm (k) : MeasurableSet (S ∩ O k) := (measurableSet_gap_surface hs).inter (ho k).measurableSet
    rw [ae_restrict_iff' (hm k)]
    filter_upwards [ae_all_iff.mpr (fun l : T =>
      (ae_restrict_iff' ((hm l.val).inter (hm k))).mp (he l.val k))] with z hz hzk
    have hw : z ∈ W := mem_iUnion.mpr ⟨k,hzk.2⟩
    simp only [d,dite_eq_left hw]
    exact hz (j ⟨z,hw⟩) ⟨⟨hzk.1,hj ⟨z,hw⟩⟩,hzk⟩
  have hloc : LocallyIntegrableOn d I μ := by
    intro x hx
    let k : I := ⟨x,hx⟩
    have huv : S ∩ O k ∈ 𝓝[I] x := inter_mem (mem_of_superset self_mem_nhdsWithin hI)
      (mem_nhdsWithin_of_mem_nhds ((ho k).mem_nhds (hc k)))
    refine ⟨S ∩ O k,huv,?_⟩
    exact (hi k).integrable.abs.congr ((hd k).mono fun _ hz => hz.symm)
  have hmeas := hloc.aestronglyMeasurable.aemeasurable
  let D := fun x => |hmeas.mk d x|
  have hD (k) : ∀ᵐ z ∂(μ).restrict (S ∩ O k), D z = |f k z| := by
    filter_upwards [hd k,ae_restrict_of_ae_restrict_of_subset (hsub k) hmeas.ae_eq_mk] with z hz hz'
    unfold D
    rw [← hz',hz,abs_abs]
  have hc' : I ⊆ ⋃ c, O c := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hc ⟨x,hx⟩⟩
  have hI' (k) : I ∩ O k ⊆ S ∩ O k := inter_subset_inter hI (Subset.refl _)
  have heq : d =ᵐ[(μ).restrict I] D := by
    apply ae_restrict_of_open_cover ho hc'
    intro k
    exact ae_restrict_of_ae_restrict_of_subset (hI' k)
      (((hd k).and (hD k)).mono fun _ h => h.1.trans h.2.symm)
  refine ⟨D,continuous_abs.measurable.comp hmeas.measurable_mk,fun _ => abs_nonneg _,hloc.congr heq,?_,?_⟩
  · apply ae_restrict_of_open_cover ho hc'
    intro k
    refine ae_restrict_of_ae_restrict_of_subset (hI' k) ?_
    filter_upwards [hD k,hb k] with z he₀ hb₀
    rwa [he₀,← abs_of_nonneg (sq_nonneg ‖z‖),← abs_mul]
  intro c hc₀
  let k : I := ⟨c,hc₀⟩
  exact ⟨n k,O k,f k,ho k,hc k,hsub k,hn k,hi k,ht k,hD k⟩

end RemovableSingularityLean.Weights
