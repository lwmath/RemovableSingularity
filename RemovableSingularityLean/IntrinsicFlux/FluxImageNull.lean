/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParams
public import RemovableSingularityLean.OneSidedCurvature.MassCutNull
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Surface images of shifted minimizing parameters

§5. Both images are σ-compact. Discarding the last
parameters leaves the same surface image up to an area-null set,
so the open radial sections suffice when summing over centers.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_image_null {S P : Set E3} {p : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, (A (0,θ)).1 = p) :
    let J := fluxParams S P d k p A
    let X := fun q => (A q).1
    MeasurableSet (X '' J) ∧ MeasurableSet (X '' massBeforeCut J) ∧
      X '' J ⊆ S ∧ X '' J =ᵐ[surfaceMeasure E3] X '' massBeforeCut J := by
  intro J X
  have hJ : IsSigmaCompact J := flux_params_sigma hs hp hk hδ hA h0
  have hcut : massBeforeCut J ⊆ J := fun _ h => h.1
  have hl : 0 < k * cappedRadius S d p / 20 :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have ht (q) (hq : q ∈ J) : q.1 ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hl.trans hq.1.1.1), hq.1.1.2⟩
  have hX (q) (hq : q ∈ J) : DifferentiableAt ℝ X q :=
    (hA.position (ht q hq) q.2).1.differentiableAt one_ne_zero
  have hc : ContinuousOn X J := fun q hq => (hX q hq).continuousAt.continuousWithinAt
  have hm {D : Set Q} (hD : IsSigmaCompact D) (hsub : D ⊆ J) : MeasurableSet (X '' D) := by
    obtain ⟨K,hK,he⟩ := hD.image_of_continuousOn (hc.mono hsub)
    rw [← he]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  refine ⟨hm hJ Subset.rfl, hm (mass_before_cut hJ).1 hcut,
    image_subset_iff.mpr (fun q hq => (hA _ (ht q hq) q.2).1.1), ?_⟩
  refine ae_eq_set.mpr ⟨?_, by rw [sdiff_eq_empty.mpr (image_mono hcut), measure_empty]⟩
  refine mass_cut_null (z := p) (L := ∅) (a := π) hJ (fun _ h => h.elim) ?_ ?_
  · rw [union_empty]
    exact hX
  rw [union_empty]
  exact subset_insert _ _

end RemovableSingularityLean.IntrinsicFlux
