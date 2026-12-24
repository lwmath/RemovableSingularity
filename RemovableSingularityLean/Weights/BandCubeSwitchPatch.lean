/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSwitchBorel
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# A patch formula for the exchange term

§6 and §7. The finite sum attached to the
recentered frame agrees pointwise with a measurable formula in the
original labels, including at the endpoints of the count segment.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine Finset InnerProductSpace LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Topology

variable {S : Set E3} {s r : Finset ℝ} {a d : ℝ → E3 → ℝ} {M T : ℝ}
  {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n N : E3 → E3}

@[expose] noncomputable def bandCubePatchSwitch (F : E3 → E3 → ℝ)
    (W : E3 → ℝ) (g : ℝ → ℝ) (θ T : ℝ) (n : E3 → E3)
    (s : Finset ℝ) (a : ℝ → E3 → ℝ) (x : E3) : ℝ :=
  let b := fun y => a y x
  let f := fun y => bandPoint x (n x) (b y)
  let Y := fun y => svProj (n x) (bandRaise x (bandHeightForm id a x y))
  bandCubeSwitch s b (W ∘ f) g θ T (joP F (x,n x)) Y

theorem band_cube_switch_patch (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hpatch : bandPatch S (bandLength (δ (i+1)*M)) x n s a)
    (hf : bandFrame S M δ i x p N r d)
    (ht : ∀ t ∈ bandAtoms S x (gapBaseNormal S x x) (bandLength (δ (i+1)*M)),
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0)
    {F : E3 → E3 → ℝ} (hh : ∀ v (t : ℝ), F x (t • v) = |t| * F x v)
    {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ)
    {W : E3 → ℝ} (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    {W' : E3 → ℝ} (hw' : EqOn W W' (countDomain S M δ i)) (hw₀ : ∀ z, 0 ≤ W' z) :
    let T := bandLength (δ (i+1)*M)
    let w := fun z => bandMass W (p x) (N x) (d z x)
    let Y := fun y => bandRaise x (bandHeightForm p d x y)
    let P := joP F (x,gapBaseNormal S x x)
    (∑ j ∈ switchPairs r 0 T, bandSwitchFactor P Y j * switchRectangle r w g θ j) =
      bandCubePatchSwitch F W' g θ T n s a x := by
  intro T w Y P
  obtain ⟨b,hb,hsg,h₀,hr,hpoint,hY⟩ := band_cube_frame_match hs hx hx' hpatch hf ht
  have hz := hf.2.2.2.2.2.2.2.1
  let f := fun y => bandPoint x (n x) (a y x)
  let U := fun y => svProj (n x) (bandRaise x (bandHeightForm id a x y))
  have hm (y) (hy : y ∈ s) (h : |b y| ≤ T) : w (b y) = (W' ∘ f) y := by
    have hr' : b y ∈ r := by rw [hr];exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,h⟩)
    have hmem := (hf.2.2.2.2.2.2.2.2.2.2.2.1 _ hr').2.2.2
    refine (hw' hmem).trans (congrArg W' ?_)
    rw [bandHit,hf.1,hf.2.2.2.2.2.2.2.2.2.1 _ hr',hpoint]
  have hbase := hpatch.2.2.2.2.self_of_nhdsWithin hx
  have hP : P = joP F (x,n x) := by
    unfold P
    rcases hbase.1 with h|h
    · rw [h]
    rw [h,tube_hessian_even hh]
  have hpos : 0 < (W' ∘ f) 0 := by
    have h0 := hm 0 hpatch.2.1 (by rw [h₀,abs_zero];exact (exp_pos _).le)
    rw [h₀] at h0
    exact (show 0 < w 0 from hw _ (hf.2.2.2.2.2.2.2.2.2.2.2.1 0 hz).2.2.2).trans_eq h0
  rw [hP]
  refine (band_cube_switch_relabel hb h₀ hr hm (Y := U) hY _ _ _).trans ?_
  rcases hsg with h|h
  · rw [h];rfl
  rw [h]
  exact band_cube_switch_sign hg hpatch.2.1 hbase.2.1 (fun _ _ => hw₀ _) hpos _ _ _ _

theorem band_cube_patch_switch_measurable {F : E3 → E3 → ℝ} {S R : Set E3}
    {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ} {n : E3 → E3}
    (h : ∀ x ∈ R, bandPatch S T x n s a)
    (hF : ∀ x ∈ R, ContDiffAt ℝ 3 (Function.uncurry F) (x,n x))
    {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ)
    {W : E3 → ℝ} (hw : Measurable W) :
    Measurable (fun x : R => bandCubePatchSwitch F W g θ T n s a x) := by
  let b := fun (x : R) y => a y x
  let f := fun (x : R) y => bandPoint x (n x) (b x y)
  let m := fun x => W ∘ f x
  let Y := fun (x : R) y => svProj (n x) (bandRaise x (bandHeightForm id a x y))
  let P := fun x : R => joP F (x,n x)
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
  refine band_cube_switch_measurable hg ha hm (P := P) (Y := Y) ?_ θ T
  intro i _ j _
  have hc : Continuous (fun p : R × E3 => P p.1 p.2 p.2) :=
    ((hP.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  exact hc.measurable.comp (measurable_id.prodMk ((hY i).sub (hY j)))

end RemovableSingularityLean.Weights
