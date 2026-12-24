/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSwitchPatch
public import RemovableSingularityLean.Weights.BandCubeRayMeasurable
import RemovableSingularityLean.Weights.BandStep
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# The measurable exchange field on the counting domain

§6 and §7. At every base point the same field
is given by the actual mass rectangles in any recentered frame.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine InnerProductSpace LocalGeometry
open OneSidedCurvature Metric
open scoped RealInnerProductSpace ContDiff Topology

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_cube_switch_output {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hframe : ∀ x ∈ countDomain S M δ (i+1), ∃ p n s a, bandFrame S M δ i x p n s a)
    (ht : ∀ x ∈ countDomain S M δ (i+1), ∀ t ∈ bandAtoms S x (gapBaseNormal S x x)
        (bandLength (δ (i+1)*M)),
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0)
    {F : E3 → E3 → ℝ}
    (hg : ∀ x ∈ S, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ x ∈ S, ∀ v (t : ℝ), F x (t • v) = |t| * F x v)
    {g : ℝ → ℝ} (hk : Continuous g) (θ : ℝ)
    {W : E3 → ℝ} (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hr : bandRegular E3 S (countDomain S M δ i) W) :
    ∃ U : E3 → ℝ, Measurable U ∧
      ∀ x ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i x p n s a →
      let T := bandLength (δ (i+1)*M)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun y => bandMass W (p x) (n x) (a y x)
      let P := joP F (x,gapBaseNormal S x x)
      U x = ∑ j ∈ switchPairs s 0 T, bandSwitchFactor P Y j * switchRectangle s m g θ j := by
  let D := countDomain S M δ i
  let R := countDomain S M δ (i+1)
  let T := bandLength (δ (i+1)*M)
  let W' := D.indicator W
  have heW : EqOn W W' D := fun _ hz => (indicator_of_mem hz _).symm
  have hw₀ (z) : 0 ≤ W' z := Set.indicator_nonneg (fun z hz => (hw z hz).le) z
  choose! p n s a hf using hframe
  let B := fun x =>
    let Y := fun y => bandRaise x (bandHeightForm (p x) (a x) x y)
    let m := fun y => bandMass W (p x x) (n x x) (a x y x)
    let P := joP F (x,gapBaseNormal S x x)
    ∑ j ∈ switchPairs (s x) 0 T, bandSwitchFactor P Y j * switchRectangle (s x) m g θ j
  have H (x) (hx : x ∈ R) {N t b} (h : bandPatch S T x N t b) :
      B x = bandCubePatchSwitch F W' g θ T N t b x :=
    band_cube_switch_patch hs hx.1.1 hx.1.2.1 h (hf x hx) (ht x hx) (hh x hx.1.1)
      hk θ hw heW hw₀
  refine ⟨R.indicator B,?_,?_⟩
  · have hD := count_domain_measurable hs hp M δ i
    have hW := (band_cube_weight_continuous hs hw hr θ).1
    have hw' : Measurable W' := band_cube_local_indicator hD fun _ _ =>
      ⟨univ,univ_mem,isOpen_univ,(continuousOn_iff_continuous_domRestrict.mp
        (hW.mono inter_subset_left)).measurable⟩
    refine band_cube_local_indicator (count_domain_measurable hs hp M δ (i+1)) ?_
    intro x hx
    obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (band_patch (hf x hx))
    obtain ⟨V,hV,ho,hx'⟩ := _root_.mem_nhds_iff.mp hu
    have hloc (z) (hz : z ∈ R ∩ V) : bandPatch S T z (n x) (s x) (a x) :=
      hU ⟨hV hz.2,hz.1.1.1⟩
    have hF (z) (hz : z ∈ R ∩ V) : ContDiffAt ℝ 3 (Function.uncurry F) (z,n x z) := by
      refine hg z hz.1.1.1 _ ?_
      rcases ((hloc z hz).2.2.2.2.self_of_nhdsWithin hz.1.1.1).1 with h|h <;>
        simpa only [h,norm_neg] using norm_gapBaseNormal hs hz.1.1.1
    refine ⟨V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx'),ho,?_⟩
    have he : (fun z : ↥(R ∩ V) => B z) =
        fun z : ↥(R ∩ V) => bandCubePatchSwitch F W' g θ T (n x) (s x) (a x) z :=
      funext fun z => H z z.property.1 (hloc z z.property)
    rw [he]
    exact band_cube_patch_switch_measurable hloc hF hk θ hw'
  intro x hx q N t b hf' T' Y w P
  rw [indicator_of_mem hx]
  have h := (band_patch hf').self_of_nhdsWithin hx.1.1
  exact (H x hx h).trans (band_cube_switch_patch hs hx.1.1 hx.1.2.1 h hf' (ht x hx)
    (hh x hx.1.1) hk θ hw heW hw₀).symm

end RemovableSingularityLean.Weights
