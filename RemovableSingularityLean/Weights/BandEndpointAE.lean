/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEndpointPull
public import RemovableSingularityLean.Weights.BandEndpointLip
public import RemovableSingularityLean.Weights.BandSurfaceAE
public import RemovableSingularityLean.Weights.BandFrame

/-!
# Simultaneous surface differentiability of the clipped endpoints
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

private theorem finite_local_ae {P : ℝ → E3 → Prop}
    (hp : ∀ y ∈ s, ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ z ∂(surfaceMeasure E3).restrict (S ∩ U), P y z) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ z ∂(surfaceMeasure E3).restrict (S ∩ U), ∀ y ∈ s, P y z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨univ,isOpen_univ,mem_univ _,Eventually.of_forall (by simp)⟩
  | @insert b s hb ih =>
    obtain ⟨U,ho,hx,hU⟩ := hp b (Finset.mem_insert_self _ _)
    obtain ⟨V,ho',hx',hV⟩ := ih (fun y hy => hp y (Finset.mem_insert_of_mem hy))
    refine ⟨U ∩ V,ho.inter ho',⟨hx,hx'⟩,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_right S inter_subset_left) hU,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right S inter_subset_right) hV]
      with z hz hz'
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact hz
    · exact hz' _ h

theorem band_endpoint_ae (hs : embedded_surface S) (hx : x ∈ S)
    (hf : bandFrame S M δ i x p n s a) (T : ℝ) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ z ∂(surfaceMeasure E3).restrict (S ∩ U), bandEndpointWithin S s a T z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hi,_,ha,_⟩ := hf
  unfold bandEndpointWithin
  apply finite_local_ae
  intro y hy
  by_cases h : y = 0
  · exact ⟨univ,isOpen_univ,mem_univ _,Eventually.of_forall (fun _ hn => (hn h).elim)⟩
  obtain ⟨⟨_,_,hv,hl⟩,hm⟩ := band_endpoint_lip (fun c h => (ha c h).1) hi T hy h
  obtain ⟨U,ho,hx',hU⟩ := band_surface_ae hs hx hv hl
  obtain ⟨V,ho',hx'',hV⟩ := finite_local_ae (s := bandOpposite s y)
    (P := fun b z => DifferentiableWithinAt ℝ (bandClipBias
      (fun w => min (bandLabelMeet a y b w) (bandLabelStop a T y w))) S z) (by
        intro b hb
        obtain ⟨_,_,hv',hl'⟩ := hm b hb
        exact band_surface_ae hs hx hv' hl')
  refine ⟨U ∩ V,ho.inter ho',⟨hx',hx''⟩,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (inter_subset_inter_right S inter_subset_left) hU,
    ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right S inter_subset_right) hV]
    with z hz hz'
  exact fun _ => ⟨hz,hz'⟩

end RemovableSingularityLean.Weights
