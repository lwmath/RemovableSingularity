/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubePatchMeasurable
import RemovableSingularityLean.Weights.BandStep
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Measurable normal outputs on the whole counting domain

§6 and §7. Choose any one frame at each
point. Local comparison proves that the outputs agree with every
frame, so a countable open cover suffices for measurability.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine InnerProductSpace LocalGeometry
open OneSidedCurvature IntrinsicFlux Metric
open scoped RealInnerProductSpace ContDiff Topology

local notation "Output" => E3 × E3 × ℝ × ℝ × ℝ × ℝ
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_cube_local_indicator {E : Type} [Zero E] [MeasurableSpace E]
    {R : Set E3} {f : E3 → E} (hm : MeasurableSet R)
    (h : ∀ x ∈ R, ∃ U ∈ 𝓝[R] x, IsOpen U ∧ Measurable (fun z : ↥(R ∩ U) => f z)) :
    Measurable (R.indicator f) := by
  choose! U hU ho hc using h
  obtain ⟨u,hus,huc,hu⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · intro A hA
    have hh : (R.domRestrict (R.indicator f)) ⁻¹' A =
        ((↑) : R → E3) ⁻¹' (⋃ y ∈ u, ((↑) : ↥(R ∩ U y) → E3) '' {z : ↥(R ∩ U y) | f z ∈ A}) := by
      ext z
      rw [mem_preimage,mem_preimage,mem_iUnion₂]
      change R.indicator f z ∈ A ↔ _
      rw [indicator_of_mem z.property]
      constructor
      · intro hz
        obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hu z.property)
        exact ⟨y,hy,⟨z,z.property,hy'⟩,hz,rfl⟩
      rintro ⟨y,hy,w,hw,hw'⟩
      rw [← hw']
      exact hw
    rw [hh]
    exact measurable_subtype_coe (MeasurableSet.biUnion huc fun y hy =>
      (hm.inter (ho y (hus hy)).measurableSet).subtype_image (hc y (hus hy) hA))
  have hh : Rᶜ.domRestrict (R.indicator f) = fun _ => (0:E) :=
    funext fun z => indicator_of_notMem z.property _
  rw [hh]
  exact measurable_const

theorem band_cube_weight_continuous {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
    (hs : embedded_surface S) {W : E3 → ℝ}
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hr : bandRegular E3 S (countDomain S M δ i) W) (θ : ℝ) :
    ContinuousOn W (countDomain S M δ i) ∧ ContinuousOn (bandZ S W θ) (countDomain S M δ i) := by
  refine ⟨fun x hx => (band_regular_within hs hx.1.1 hx.1.2.1 hr hx).continuousWithinAt.mono
    (fun _ hz => hz.1.1),?_⟩
  intro x hx
  obtain ⟨p,hp,hc,hm,he,_⟩ := band_retract hs hx.1.1 hx.1.2.1
  have hc' : ContDiffAt ℝ 1 (fun z => W (p z)) x := hr p x hc hm (by rwa [hp])
  have hw' : ContDiffAt ℝ 1 (fun z => log (W (p z))) x :=
    hc'.log (by rw [hp]; exact (hw x hx).ne')
  have hg := flux_branch_gradient_continuous hs hx.1.1 (Y := fun z => log (W z)) hw'
    (he.mono fun z hz => by simp only [hz])
  have hn : ContDiffAt ℝ 1 (fun z : E3 => log ‖z‖) x :=
    (contDiffAt_id.norm ℝ (norm_pos_iff.mp hx.1.2.1)).log hx.1.2.1.ne'
  have hg' := flux_branch_gradient_continuous hs hx.1.1 hn Filter.EventuallyEq.rfl
  have hθ : ContinuousWithinAt (fun _ : E3 => θ) S x := continuousWithinAt_const
  have hh : ContinuousWithinAt (bandZ S W θ) S x := (continuousWithinAt_id.norm.smul hg).sub
    (hθ.smul (continuousWithinAt_id.norm.smul hg'))
  exact hh.mono (fun _ hz => hz.1.1)

theorem band_cube_ray_measurable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hframe : ∀ x ∈ countDomain S M δ (i+1), ∃ p n s a, bandFrame S M δ i x p n s a)
    (ht : ∀ x ∈ countDomain S M δ (i+1), ∀ t ∈ bandAtoms S x (gapBaseNormal S x x)
        (bandLength (δ (i+1)*M)),
      ∃ f, defines_surface_at 2 f S (bandPoint x (gapBaseNormal S x x) t) ∧
        fderiv ℝ f (bandPoint x (gapBaseNormal S x x) t) (gapBaseNormal S x x) ≠ 0)
    {F : E3 → E3 → ℝ}
    (hg : ∀ x ∈ S, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ x ∈ S, ∀ v (t : ℝ), F x (t • v) = |t| * F x v)
    {g : ℝ → ℝ} (hk : Continuous g) (hi : Integrable g) (θ : ℝ)
    {W : E3 → ℝ} (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hr : bandRegular E3 S (countDomain S M δ i) W) :
    ∃ B : E3 → Output, Measurable B ∧
      ∀ x ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i x p n s a →
      let T := bandLength (δ (i+1)*M)
      let w := bandMass W x (n x)
      let V := fun y => bandZ S W θ (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      B x = bandCubeRayValues F x (gapBaseNormal S x x) s w g θ T Y V := by
  let D := countDomain S M δ i
  let R := countDomain S M δ (i+1)
  let T := bandLength (δ (i+1)*M)
  let Z := bandZ S W θ
  let W' := D.indicator W
  let Z' := D.indicator Z
  have heW : EqOn W W' D := fun _ hz => (indicator_of_mem hz _).symm
  have heZ : EqOn Z Z' D := fun _ hz => (indicator_of_mem hz _).symm
  choose! p n s a hf using hframe
  let B := fun x => bandCubeRayValues F x (gapBaseNormal S x x) (s x)
    (bandMass W x (n x x)) g θ T (fun y => bandRaise x (bandHeightForm (p x) (a x) x y))
    (fun y => Z (bandPoint x (n x x) y))
  have H (x) (hx : x ∈ R) {N t b} (h : bandPatch S T x N t b) :
      B x = bandCubePatchValues F W' Z' g θ T N t b x :=
    band_cube_ray_patch hs hx.1.1 hx.1.2.1 h (hf x hx) (ht x hx) (hh x hx.1.1)
      hk hi θ hw heW heZ
  refine ⟨R.indicator B,?_,?_⟩
  · have hD := count_domain_measurable hs hp M δ i
    obtain ⟨hW,hZ⟩ := band_cube_weight_continuous hs hw hr θ
    have hw' : Measurable W' := band_cube_local_indicator hD fun _ _ =>
      ⟨univ,univ_mem,isOpen_univ,(continuousOn_iff_continuous_domRestrict.mp
        (hW.mono inter_subset_left)).measurable⟩
    have hz' : Measurable Z' := band_cube_local_indicator hD fun _ _ =>
      ⟨univ,univ_mem,isOpen_univ,(continuousOn_iff_continuous_domRestrict.mp
        (hZ.mono inter_subset_left)).measurable⟩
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
        fun z : ↥(R ∩ V) => bandCubePatchValues F W' Z' g θ T (n x) (s x) (a x) z :=
      funext fun z => H z z.property.1 (hloc z z.property)
    rw [he]
    exact band_cube_patch_measurable hloc hF hk hi θ hw' hz'
  intro x hx q N t b hf' T' w V Y
  rw [indicator_of_mem hx]
  have h := (band_patch hf').self_of_nhdsWithin hx.1.1
  exact (H x hx h).trans (band_cube_ray_patch hs hx.1.1 hx.1.2.1 h hf' (ht x hx)
    (hh x hx.1.1) hk hi θ hw heW heZ).symm

end RemovableSingularityLean.Weights
