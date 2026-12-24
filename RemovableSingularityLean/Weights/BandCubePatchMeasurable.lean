/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeRayPatch
import RemovableSingularityLean.Weights.BandCubeEntriesMeasurable
import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Measurability of physical fields on a fixed patch

§6. The ambient derivative on a fixed label
is measurable. On the patch it is projected using its continuous
unit normal.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine InnerProductSpace LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Topology

theorem band_cube_patch_measurable {F : E3 → E3 → ℝ} {S R : Set E3}
    {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ} {n : E3 → E3}
    (h : ∀ x ∈ R, bandPatch S T x n s a)
    (hF : ∀ x ∈ R, ContDiffAt ℝ 3 (Function.uncurry F) (x,n x))
    {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g) (θ : ℝ)
    {W : E3 → ℝ} {Z : E3 → E3} (hw : Measurable W) (hZ : Measurable Z) :
    Measurable (fun x : R => bandCubePatchValues F W Z g θ T n s a x) := by
  let b := fun (x : R) y => a y x
  let f := fun (x : R) y => bandPoint x (n x) (b x y)
  let m := fun x => W ∘ f x
  let V := fun x => Z ∘ f x
  let Y := fun (x : R) y => svProj (n x) (bandRaise x (bandHeightForm id a x y))
  let P := fun x : R => joP F (x,n x)
  let Q := fun x y => (toDual ℝ E3).symm (P x (Y x y))
  let J := fun (x : R) y => -tubeCross (n x) (Y x y)
  let B := fun x y => P x (Y x y) (Y x y)
  have hn : Continuous (fun x : R => n x) :=
    continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn n R from fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
  have hb (y) (hy : y ∈ s) : Continuous (fun x => b x y) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn (a y) R from
      fun x hx => ((h x hx).2.2.2.1 y hy).continuousAt.continuousWithinAt)
  have hf (y) (hy : y ∈ s) : Continuous (fun x => f x y) :=
    continuous_subtype_val.add (((hb y hy).mul continuous_subtype_val.norm).smul hn)
  have hm (y) (hy : y ∈ s) : Measurable (fun x => m x y) :=
    hw.comp (hf y hy).measurable
  have hv (y) (hy : y ∈ s) : Measurable (fun x => V x y) :=
    hZ.comp (hf y hy).measurable
  have ha (y) (hy : y ∈ s) : Measurable (fun x => b x y) := (hb y hy).measurable
  have hproj {D : R → E3} (hd : Measurable D) :
      Measurable (fun x : R => svProj (n x) (D x)) :=
    hd.sub ((hn.measurable.inner (𝕜 := ℝ) hd).smul hn.measurable)
  have hY (y : ℝ) : Measurable (fun x => Y x y) := by
    have hh : Measurable (fun x : R => bandHeightForm id a x y) :=
      (measurable_fderiv ℝ (fun z : E3 => log (|a y z| * ‖z‖))).comp measurable_subtype_coe
    exact hproj (measurable_subtype_coe.norm.smul
      ((toDual ℝ E3).symm.continuous.measurable.comp hh))
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun x =>
    (joP_diff (hF x x.property)).continuousAt.comp (f := fun z : R => ((z:E3),n z)) (x := x)
      (continuous_subtype_val.prodMk hn).continuousAt
  have hQ (y : ℝ) : Measurable (fun x => Q x y) := by
    have hc : Continuous (fun p : R × E3 => (toDual ℝ E3).symm (P p.1 p.2)) :=
      (toDual ℝ E3).symm.continuous.comp ((hP.comp continuous_fst).clm_apply continuous_snd)
    exact hc.measurable.comp (measurable_id.prodMk (hY y))
  have hJ (y : ℝ) : Measurable (fun x => J x y) := by
    have hc : Continuous (fun p : E3 × E3 => -tubeCross p.1 p.2) :=
      ((tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd).neg
    exact hc.measurable.comp (hn.measurable.prodMk (hY y))
  have hB (y : ℝ) : Measurable (fun x => B x y) := by
    have hc : Continuous (fun p : R × E3 => P p.1 p.2 p.2) :=
      ((hP.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    exact hc.measurable.comp (measurable_id.prodMk (hY y))
  have hH := hproj (band_cube_H_measurable ha hm hv hg θ T)
  have hA := band_cube_A_measurable (V := Y) ha hm (fun y _ => hY y) hi θ T
  have hM := band_cube_mixed_measurable (Q := Q) ha hm (fun y _ => hQ y) hv hg θ T
  have hL := band_cube_mixed_measurable (Q := J) ha hm (fun y _ => hJ y) hv hg θ T
  have h₂ := band_cube_A_measurable (V := B) ha hm (fun y _ => hB y) hi θ T
  have h₀ := band_cube_A_measurable (V := fun _ _ => (1:ℝ)) ha hm
    (fun _ _ => measurable_const) hi θ T
  exact hH.prodMk (hA.prodMk (hM.prodMk ((continuous_abs.measurable.comp hL).prodMk (h₂.prodMk h₀))))

end RemovableSingularityLean.Weights
