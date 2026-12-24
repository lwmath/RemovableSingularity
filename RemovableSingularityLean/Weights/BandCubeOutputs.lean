/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeRayMeasurable
public import RemovableSingularityLean.Weights.BandChartEdge

/-!
# The measurable fields used in the cube and weak equation estimates

§6 and §7. The same fields can be evaluated
using signed distances on a normal line or using the moving labels
of any recentered frame.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory OrderedLine InnerProductSpace LocalGeometry
open OneSidedCurvature Metric Bundle Manifold
open scoped RealInnerProductSpace ContDiff Topology Manifold Bundle

private theorem band_cube_center_labels {s : Finset ℝ} {a w m : ℝ → ℝ} {Z V : ℝ → E3}
    (ha : ∀ y ∈ s, a y = y) (hm : ∀ y ∈ s, m y = w y) (hV : ∀ y ∈ s, Z y = V y)
    (g : ℝ → ℝ) (θ T : ℝ) :
    (∀ D : ℝ → ℝ, (∫ u, bandA g θ s 0 id w T D u ∂biasMeasure) =
      ∫ u, bandA g θ s 0 a m T D u ∂biasMeasure) ∧
    ∀ Q : ℝ → E3, edgeAverage s w g θ T (fun _ _ => Q) V 0 =
      edgeAverage s m g θ T (fun _ _ => Q) Z 0 := by
  constructor
  · intro D
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [bandA,bandBoundary,id_eq,Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    have he : (∑ z ∈ s, if entryTime 0 z u < entryTime 0 y u then w z else 0) =
        ∑ z ∈ s, if entryTime 0 (a z) u < entryTime 0 y u then m z else 0 :=
      Finset.sum_congr rfl fun z hz => by rw [ha z hz,hm z hz]
    rw [ha y hy,hm y hy,he]
  intro Q
  unfold edgeAverage
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  refine Finset.sum_congr rfl fun y hy => ?_
  have h := (Finset.mem_filter.mp hy).1
  have hw : (∑ z ∈ preceding s 0 y u, m z) = ∑ z ∈ preceding s 0 y u, w z :=
    Finset.sum_congr rfl fun z hz => hm z (Finset.mem_filter.mp hz).1
  have hz : (∑ z ∈ preceding s 0 y u, m z • Z z) = ∑ z ∈ preceding s 0 y u, w z • V z := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hm z (Finset.mem_filter.mp hz).1,hV z (Finset.mem_filter.mp hz).1]
  simp only [entryDensity,entryMean,entryMass,hw,hz,hm y h,hV y h]

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_cube_outputs (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4)
    (N : ℕ) :
    let F := fun y w => chartIntegrand φ G (y,w)
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {W : E3 → ℝ},
    (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
    ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
    ∀ {θ J : ℝ}, 0 < θ → 0 < J →
    let L := δ (i+1)*M
    let T := bandLength L
    let g := scaledKernel k L J
    ∃ (H A : E3 → E3) (mixed curl square mass : E3 → ℝ),
      Measurable H ∧ Measurable A ∧ Measurable mixed ∧ Measurable curl ∧
      Measurable square ∧ Measurable mass ∧
      ∀ x ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i x p n s a →
      let ν := gapBaseNormal S x x
      let w := bandMass W x (n x)
      let V := fun y => bandZ S W θ (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let P := joP F (x,ν)
      let Q := fun y => (toDual ℝ E3).symm (P (Y y))
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let av := fun B : ℝ → ℝ => ∫ u, bandA g θ s 0 b m T B u ∂biasMeasure
      H x = svProj ν (interiorAverage s w g θ T V 0) ∧
      A x = vectorDropAverage s w g θ T Y 0 ∧
      mixed x = edgeAverage s w g θ T (fun _ _ => Q) V 0 ∧
      curl x = |edgeAverage s w g θ T (fun _ _ y => -tubeCross ν (Y y)) V 0| ∧
      H x = (∫ u, bandH g θ s b m T (fun y => svProj ν (Z y)) u ∂biasMeasure) ∧
      A x = (∫ u, bandA g θ s 0 b m T Y u ∂biasMeasure) ∧
      mixed x = edgeAverage s m g θ T (fun _ _ => Q) Z 0 ∧
      curl x = |edgeAverage s m g θ T (fun _ _ y => -tubeCross ν (Y y)) Z 0| ∧
      square x = av (fun y => P (Y y) (Y y)) ∧ mass x = av (fun _ => 1) := by
  intro F
  have hg (x) (hx : x ∈ S) (v : E3) (hv : ‖v‖ = 1) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,v) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx).1))
      (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
  have hh (x) (_ : x ∈ S) : ∀ v (t : ℝ), F x (t • v) = |t| * F x v := chartIntegrand_smul φ hG x
  filter_upwards [band_frame hs hp h hd hstep N,band_segment_transverse hs h hd N]
    with M hf ht
  intro i hi W hw hr k hk hs' θ J hθ hJ L T g
  have hk' : Continuous g := continuous_scaledKernel hk L J
  have hsup := scaledKernel_support hs' hJ L
  have hint : Integrable g := hk'.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc hsup)
  obtain ⟨B,hB,hout⟩ := band_cube_ray_measurable hs hp (hf i hi)
    (fun x hx => (ht i hi x hx).2.2) hg hh hk' hint θ hw hr
  refine ⟨fun x => (B x).1,fun x => (B x).2.1,fun x => (B x).2.2.1,
    fun x => (B x).2.2.2.1,fun x => (B x).2.2.2.2.1,fun x => (B x).2.2.2.2.2,
    hB.fst,hB.snd.fst,hB.snd.snd.fst,hB.snd.snd.snd.fst,hB.snd.snd.snd.snd.fst,
    hB.snd.snd.snd.snd.snd,?_⟩
  intro x hx p n s a ha ν w V Y P Q b m Z av
  have heq : ∀ y ∈ s, b y = y := ha.2.2.2.2.2.2.2.2.2.1
  have hm (y) (hy : y ∈ s) : m y = w y := by unfold m w; rw [ha.1,heq y hy]
  have hV (y) (hy : y ∈ s) : Z y = V y := by
    unfold Z V bandHit
    rw [ha.1,ha.2.2.2.2.2.2.2.2.2.1 y hy]
  obtain ⟨hA,hE⟩ := band_cube_center_labels heq hm hV g θ T
  obtain ⟨_,hH,hD⟩ := band_cube_recurrence ha hw hθ hk' hsup
  have hn := ha.2.2.2.2.2.2.1.self_of_nhds
  rw [ha.1] at hn
  rw [← band_cube_proj_sign hn] at hH
  dsimp only
  rw [hout x hx p n s a ha]
  exact ⟨rfl,rfl,rfl,rfl,hH.symm,hD.symm,hE Q,congrArg abs (hE _),hA _,hA _⟩

end RemovableSingularityLean.Weights
