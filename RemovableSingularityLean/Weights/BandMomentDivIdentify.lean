/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDivTest
public import RemovableSingularityLean.Weights.BandMomentRotate
public import RemovableSingularityLean.Weights.BandMomentRotateFrame
public import RemovableSingularityLean.Weights.BandMomentCurlTest
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Pointwise trace of the weak derivative on the annulus

§7. The test only uses the field in a neighborhood of its
support. Extend a local choice of normal there and identify the
curl of the rotated tensor with the scaled negative divergence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "E₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {N Y : E3 → E3} {L : Fin 3 → E3 → E3}

private theorem band_moment_div_chart {U : Set E3} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hu : IsOpen U) (hp : proper_in S U)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y)) :
    ∃ (m : E3 → E3) (O : Set E3), ContDiff ℝ 1 m ∧ IsCompact (S ∩ tsupport m) ∧
      IsOpen O ∧ x ∈ O ∧ EqOn m N (S ∩ O) ∧ ∀ y ∈ O, ‖m y‖ = 1 := by
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  obtain ⟨B,hB,hB'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨V,hV,ho,hx'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hB (inter_mem (hu.mem_nhds (hp.1 hx)) (gap_local_normal_eventually hg)))
  obtain ⟨K,hK,hxK,hKV⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr hx')
  obtain ⟨χ,_,hχ,hχ',ht,_,hone,_⟩ := mass_cutoff hK ho hKV
  let m := fun y => χ y • gapLocalNormal g y
  have ht' : tsupport m ⊆ tsupport χ := by
    refine closure_mono fun y hy => ?_
    intro h
    exact hy (show m y = 0 by unfold m; rw [h,zero_smul])
  have he' (y) (hy : y ∈ interior K) : m y = gapLocalNormal g y := by
    unfold m
    rw [hone y (interior_subset hy),one_smul]
  refine ⟨m,V ∩ interior K,?_,hp.isCompact_inter
    (hχ'.isCompact.of_isClosed_subset (isClosed_tsupport _) ht')
    (fun _ h => (hV (ht (ht' h))).2.1), ho.inter isOpen_interior,
    ⟨hx',hxK (mem_singleton x)⟩,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : y ∈ V
    · exact hχ.contDiffAt.smul (hV h).2.2.1
    have hz : m =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.Eventually.mono ((isClosed_tsupport m).isOpen_compl.mem_nhds
        (mt (fun h => ht (ht' h)) h)) fun z hz => image_eq_zero_of_notMem_tsupport hz
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · intro y hy
    exact (he' y hy.2.2).trans (hB' ⟨(hV hy.2.1).1,hy.1⟩).symm
  · intro y hy
    rw [he' y hy.2]
    exact (hV hy.1).2.2.2.1

theorem band_moment_div_identify {U D : Set E3} {F : E3 → E3 → ℝ}
    {d : E3 → ℝ} {Y₀ : E3 → E3}
    (hs : embedded_surface S) (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hu : IsOpen U) (hp : proper_in S U)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hf : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ x ∈ S, ∀ z (c : ℝ), F x (c • z) = |c| * F x z)
    (hd : D ⊆ S) (he : ∀ x ∈ D, Y₀ =ᶠ[𝓝[S] x] Y)
    (ht : ∀ x ∈ D, ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧
      IntegrableOn d (S ∩ O) μ ∧ higherLocalTest S O 1 d 0 (bandHeightFlux F S Y₀) 0) :
    let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
    (∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Z y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => Z y i) 2 ((μ).restrict S)) atTop (𝓝 0)) →
    ∀ᵐ x ∂(μ).restrict D, ∀ e b a z : E3, tubeCross e b = N x →
      tubeCross (N x) e = b → tubeCross (N x) b = -e →
      (∀ i, a i = ⟪L i x,e⟫) → (∀ i, z i = ⟪L i x,b⟫) →
      ⟪a,e⟫ + ⟪z,b⟫ = -(svAreaFactor*d x) := by
  intro Z hL
  let good := fun x => ∀ e b a z : E3, tubeCross e b = N x →
    tubeCross (N x) e = b → tubeCross (N x) b = -e →
    (∀ i, a i = ⟪L i x,e⟫) → (∀ i, z i = ⟪L i x,b⟫) →
    ⟪a,e⟫ + ⟪z,b⟫ = -(svAreaFactor*d x)
  have hl (x : D) : ∃ V : Set E3, IsOpen V ∧ x.val ∈ V ∧
      ∀ᵐ y ∂(μ).restrict (D ∩ V), good y := by
    obtain ⟨O,ho,hx,hi,hb⟩ := ht x x.property
    obtain ⟨m,W,hc',hk',hw,hx',hmN,hunit⟩ :=
      band_moment_div_chart hs (hd x.property) hu hp hc hn
    obtain ⟨B,hB,hB'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (he x x.property)
    obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hB (inter_mem (ho.mem_nhds hx)
        (inter_mem (hw.mem_nhds hx') (hu.mem_nhds (hp.1 (hd x.property))))))
    let V := ball x.val r
    have hvo : V ⊆ O := fun _ h => (hV h).2.1
    have hvw : V ⊆ W := fun _ h => (hV h).2.2.1
    have hk (a : E3 → ℝ) (ha : tsupport a ⊆ V) : IsCompact (S ∩ tsupport a) :=
      hp.isCompact_inter ((isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_tsupport _) (ha.trans ball_subset_closedBall)) (fun _ h => (hV (ha h)).2.2.2)
    let A := fun (i j : Fin 3) y => ⟪E₀ i,bandCurlFlux m (fun _ => E₀ j) y⟫
    let G := fun i y => ∑ j : Fin 3,
      (Z y j • gradient (A i j) y + A i j y • L j y)
    let T := fun y => ∑ i : Fin 3, bandCurlPair (N y) (E₀ i) (G i y)
    obtain ⟨hb',ht'⟩ := band_moment_curl_test hs hs' hm hc hn hk
      (band_moment_rotate hs' hm hc' hk' hL)
    have hmem := ae_restrict_mem («μ» := surfaceMeasure E3) ((measurableSet_gap_surface hs).inter
      (show IsOpen V from isOpen_ball).measurableSet)
    have hEq : ∀ᵐ y ∂(μ).restrict (S ∩ V), svAreaFactor*d y = T y := by
      refine higher_div_unique isOpen_ball
        ((hi.mono_set (inter_subset_inter (Subset.refl _) hvo)).const_mul svAreaFactor)
        (hb'.mono_set inter_subset_left) ((band_moment_div_test hb).mono hvo) ht' ?_
      filter_upwards [hmem] with y hy
      have hy' : Y₀ y = Y y := hB' ⟨(hV hy.2).1,hy.1⟩
      have h := (band_moment_div_rotate (Y := Y) hs hy.1 (hn y hy.1) (hf y hy.1) (hh y hy.1)).2
      simp only [bandHeightFlux,bandCurlFlux,hy',hmN (show y ∈ S ∩ W from
        ⟨hy.1,hvw hy.2⟩)] at h ⊢
      exact h
    refine ⟨V,isOpen_ball,mem_ball_self hr,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter hd (Subset.refl V)) ?_⟩
    filter_upwards [hmem,hEq] with y hy ht''
    intro e b a z ho' hb₀ he₀ ha hz
    have hm' := hmN (show y ∈ S ∩ W from ⟨hy.1,hvw hy.2⟩)
    have htan : ⟪m y,Z y⟫ = 0 := by
      rw [hm']
      exact (band_moment_div_rotate (Y := Y) hs hy.1 (hn y hy.1) (hf y hy.1) (hh y hy.1)).1
    have hd' := tube_unit_derivative (hc'.differentiable one_ne_zero y)
      (Filter.eventually_of_mem (hw.mem_nhds (hvw hy.2)) hunit)
    rw [← hm'] at ho' hb₀ he₀
    have h₀ := band_moment_rotate_frame hc' (hunit y (hvw hy.2)) ho' hb₀ he₀ htan hd' ha hz
    unfold T at ht''
    rw [← hm'] at ht''
    exact neg_eq_iff_eq_neg.mp (ht''.trans h₀).symm
  choose V ho hx h using hl
  exact ae_restrict_of_open_cover ho (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩) h

end RemovableSingularityLean.Weights
