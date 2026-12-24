/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxImageNull
public import RemovableSingularityLean.IntrinsicFlux.FluxErrorAE
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.NormNum

/-!
# Measurability of the error on a shifted fan image

§5. Before the cut the position is a measurable embedding,
so the polar error admits a measurable representative on the image.
Adding the terminal parameters changes the image only by an area-null set.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory OneSidedCurvature

local notation "Q" => ℝ × ℝ

theorem flux_image_error {S P : Set E3} {p : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, (A (0,θ)).1 = p) :
    let J := fluxParams S P d k p A
    let X := fun q => (A q).1
    let s := fluxRadius S P d k
    let l := k * cappedRadius S d p / 20
    InjOn X (massBeforeCut J) →
    (∀ q ∈ massBeforeCut J, fluxError S s (X q) = fluxPolarError A l q) →
    AEMeasurable (fluxError S s) ((surfaceMeasure E3).restrict (X '' J)) := by
  intro J X s l hi he
  let D := massBeforeCut J
  have hJ : IsSigmaCompact J := flux_params_sigma hs hp hk hδ hA h0
  have hm : MeasurableSet D := by
    obtain ⟨K,hK,hu⟩ := (mass_before_cut hJ).1
    unfold D
    exact hu ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have hc : ContinuousOn X D := by
    intro q hq
    have ht : q.1 ∈ Ioo (-δ) (2*d) :=
      ⟨(neg_lt_zero.mpr hδ).trans (hl.trans hq.1.1.1.1),hq.1.1.1.2⟩
    exact (hA.position ht q.2).1.continuousAt.continuousWithinAt
  have hw : Measurable (massAngular A) := measurable_fderiv_apply_const ℝ A (0,1)
  have herr : Measurable (fluxPolarError A l) :=
    ((hw.snd.inner hw.fst).div (hw.fst.norm.pow_const 2)).sub
      (measurable_const.div (measurable_const.add measurable_fst))
  have hemb := hc.measurableEmbedding hm hi
  obtain ⟨g,hg,hg'⟩ := hemb.exists_measurable_extend (herr.comp measurable_subtype_coe)
    (fun _ => ⟨0⟩)
  obtain ⟨_,himage,_,hnull⟩ := flux_image_null hs hPS hp hd hk hδ hA h0
  rw [Measure.restrict_congr_set hnull]
  refine hg.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem himage] with x hx
  obtain ⟨q,hq,rfl⟩ := hx
  exact (congrFun hg' (⟨q,hq⟩ : D)).trans (he q hq).symm

end RemovableSingularityLean.IntrinsicFlux
