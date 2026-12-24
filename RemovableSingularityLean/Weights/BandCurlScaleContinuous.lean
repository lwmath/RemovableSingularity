/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleLabels
import RemovableSingularityLean.Weights.BandCubeFrameGerm
import RemovableSingularityLean.Weights.BandLabelAverageLip
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity of the physical projected field

§7. In a neighborhood of each point the projected
representative is a finite sum of continuous tangential derivatives
with Lipschitz coefficients. The statement includes the cap levels.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

variable {S : Set E3} {x z : E3} {p q n : E3 → E3} {M θ T L : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {s r : Finset ℝ} {a : ℝ → E3 → ℝ} {e : ℝ → ℝ}
  {W : E3 → ℝ} {κ : ℝ → ℝ} {Y₀ : E3 → E3}

private theorem band_curl_scale_term (hf : bandFrame S M δ i x p n s a)
    (hx : x ∈ S) (hx₀ : 0 < ‖x‖) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hr : bandRegular E3 S (countDomain S M δ i) W)
    (hk : Continuous κ) (hi : Integrable κ) (θ : ℝ) (ht : 0 < T)
    {y : ℝ} (hy : y ∈ s) (hne : y ≠ 0) :
    let w := bandLabelAverage s W p n a κ θ T y
    let h := bandHeight p a y
    ContinuousWithinAt (bandHeightField S h w) S x := by
  intro w h
  obtain ⟨_,U,hu,hL⟩ := band_label_average_lip hf hw hr hy hne hk hi θ ht
  have hw' : ContinuousAt w x := hL.continuousOn.continuousAt hu
  have hp := (band_height_tangent hf hx₀ hy hne (n x)).1
  have ha := (hf.2.2.2.2.2.2.2.2.2.1 y hy).trans_ne hne
  have hc : ContDiffAt ℝ 1 h x :=
    ((hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).1.abs ha).mul
      (hf.2.1.norm ℝ (by rw [hf.1]; exact norm_pos_iff.mp hx₀))
  let Z := fun z => (toDual ℝ E3).symm (fderiv ℝ h z)
  have hz : ContinuousAt Z x :=
    (toDual ℝ E3).symm.continuous.continuousAt.comp (hc.continuousAt_fderiv one_ne_zero)
  have hn : ContinuousAt n x := hf.2.2.2.2.2.1.continuousAt
  have htg : ContinuousAt (fun z => svProj (n z) (Z z)) x :=
    hz.sub ((hn.inner (𝕜 := ℝ) hz).smul hn)
  have he : bandHeightField S h w =ᶠ[𝓝[S] x] fun z => (w z / h z) • svProj (n z) (Z z) := by
    filter_upwards [band_patch hf,self_mem_nhdsWithin] with z hq hs'
    have hh := hq.2.2.2.2
    have hν := (hh.self_of_nhdsWithin hs').1
    rw [bandHeightField,bandTangent,band_cube_proj_sign hν]
  exact ((hw'.div hc.continuousAt hp.ne').smul htg).continuousWithinAt.congr_of_eventuallyEq
    he (he.self_of_nhdsWithin hx)

theorem band_curl_scale_representation (hs : embedded_surface S)
    (hdom : ∀ x ∈ countDomain S M δ (i+1), ∀ n : E3,
      n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      ∀ t ∈ bandAtoms S x n (bandLength (δ (i+1)*M)), bandPoint x n t ∈ countDomain S M δ i)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hk : Continuous κ) (hi : Integrable κ) (hsu : Function.support κ ⊆ Iic L)
    (hone : ∫ t, κ t = 1) (hθ : 0 < θ) (hn : ∀ t, 0 ≤ κ t) :
    let I := countDomain S M δ (i+1)
    let T := bandLength (δ (i+1)*M)
    let Y := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let Z := fun y => bandRaise x (bandHeightForm p a x y)
      Y₀ x = (∫ u, bandA κ θ s 0 b m T Z u ∂biasMeasure)) →
    ∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let w := bandLabelAverage s W p n a κ θ T
      Y =ᶠ[𝓝[I] x] fun z => ∑ y ∈ s with y ≠ 0, bandHeightField S (bandHeight p a y) (w y) z := by
  intro I T Y hY x _ p n s a hf
  have ht : 0 < T := Real.exp_pos _
  have hI : I ⊆ S := fun _ h => h.1.1
  filter_upwards [self_mem_nhdsWithin,(band_patch hf).filter_mono (nhdsWithin_mono x hI),
    nhdsWithin_le_nhds (hf.2.1.eventually (by simp)),
    (eventually_eventually_nhdsWithin.mpr hf.2.2.2.1).filter_mono (nhdsWithin_mono x hI)]
      with z hz hp hc hfix
  obtain ⟨q,r,e,hq,_,he₀,hmon,hmap,hcover⟩ := band_recenter_frame hs hz hp (hdom z hz)
  have h₁ := band_curl_scale_terms (Y₀ := Y₀) hq hz.1.2.1 hw hk hi hsu hone hθ ht hn (hY z hz _ _ _ _ hq)
  have h₂ := band_curl_scale_labels hz.1.1 hz.1.2.1 ht (hfix.self_of_nhdsWithin hz.1.1)
    (hc.differentiableAt one_ne_zero) hfix hp.2.2.2.1 hq he₀ hmon hmap hcover W κ θ
  exact h₁.trans h₂.symm

theorem band_curl_scale_continuous (hs : embedded_surface S)
    (hfr : ∀ x ∈ countDomain S M δ (i+1), ∃ p n s a, bandFrame S M δ i x p n s a)
    (hdom : ∀ x ∈ countDomain S M δ (i+1), ∀ n : E3,
      n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      ∀ t ∈ bandAtoms S x n (bandLength (δ (i+1)*M)), bandPoint x n t ∈ countDomain S M δ i)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hr : bandRegular E3 S (countDomain S M δ i) W)
    (hk : Continuous κ) (hi : Integrable κ) (hsu : Function.support κ ⊆ Iic L)
    (hone : ∫ t, κ t = 1) (hθ : 0 < θ) (hn : ∀ t, 0 ≤ κ t) :
    let I := countDomain S M δ (i+1)
    let T := bandLength (δ (i+1)*M)
    let Y := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let Z := fun y => bandRaise x (bandHeightForm p a x y)
      Y₀ x = (∫ u, bandA κ θ s 0 b m T Z u ∂biasMeasure)) →
    ContinuousOn Y I := by
  intro I T Y hY x hx
  obtain ⟨p,n,s,a,hf⟩ := hfr x hx
  let w := bandLabelAverage s W p n a κ θ T
  let B := fun y => bandHeightField S (bandHeight p a y) (w y)
  let A := s.filter (fun y => y ≠ 0)
  have ht : 0 < T := Real.exp_pos _
  have hB : ContinuousWithinAt (fun z => ∑ y ∈ A, B y z) S x :=
    tendsto_finsetSum (f := B) (a := fun y => B y x) A (fun y hy =>
      band_curl_scale_term hf hx.1.1 hx.1.2.1 hw hr hk hi θ ht
        (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  have hI : I ⊆ S := fun _ h => h.1.1
  have he : Y =ᶠ[𝓝[I] x] fun z => ∑ y ∈ A, B y z :=
    band_curl_scale_representation (Y₀ := Y₀) hs hdom hw hk hi hsu hone hθ hn hY x hx p n s a hf
  exact (hB.mono hI).congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)

end RemovableSingularityLean.Weights
