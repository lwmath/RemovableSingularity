/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCurlTest
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeEnergySign
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Identifying the scaled curl with the three component derivatives

§7. The scaled weak equations come with local orientations.
The orientation of the extended field is fixed on the whole annulus.
Taking absolute values reconciles them on the test support.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {N Y : E3 → E3} {L : Fin 3 → E3 → E3}

private theorem band_moment_curl_neg (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) :
    ∀ x ∈ S, euclideanUnitNormal S x ((-N) x) := by
  intro x hx
  obtain ⟨hu,g,hg,he⟩ := hn x hx
  refine ⟨by rw [Pi.neg_apply,norm_neg,hu],g,hg,?_⟩
  intro v hv
  rw [Pi.neg_apply,inner_neg_left,he v hv,neg_zero]

private theorem band_moment_curl_sign {m : E3 → E3} {x : E3} {O : Set E3}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (ho : IsOpen O) (hx : x ∈ S ∩ O)
    (hm : ∀ y ∈ S ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal S y y = m y ∨ gapBaseNormal S y y = -m y)) :
    m =ᶠ[𝓝[S] x] N ∨ m =ᶠ[𝓝[S] x] (-N) := by
  refine gap_normal_eventuallyEq_or_neg hx.1 (hm x hx).1.continuousAt.continuousWithinAt
    (hc x hx.1) ?_ (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2)]
    with y hy hy'
  obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs hy
  have H : euclideanUnitNormal S y (gapBaseNormal S y y) :=
    hg'.symm ▸ (tube_energy_normal hg).self_of_nhdsWithin hy
  rcases (hm y ⟨hy,hy'⟩).2 with h | h
  · rwa [← h]
  rw [h] at H
  obtain ⟨hu,u,hu',hv⟩ := H
  refine ⟨by rwa [norm_neg] at hu,u,hu',?_⟩
  intro v h'
  simpa only [inner_neg_left,neg_eq_zero] using hv v h'

theorem band_moment_curl_identify {U D : Set E3} {E : E3 → ℝ} {Y₀ : E3 → E3}
    (hs : embedded_surface S) (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hu : IsOpen U) (hp : proper_in S U)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hL : ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Y y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => Y y i) 2 ((μ).restrict S)) atTop (𝓝 0))
    (hd : D ⊆ S) (he : ∀ x ∈ D, Y₀ =ᶠ[𝓝[S] x] Y)
    (ht : ∀ x ∈ D, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ x ∈ O ∧ (∀ y ∈ S ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal S y y = m y ∨ gapBaseNormal S y y = -m y)) ∧
      IntegrableOn b (S ∩ O) μ ∧ higherLocalTest S O 1 b 0 (bandCurlFlux m Y₀) 0 ∧
      ∀ᵐ y ∂(μ).restrict (S ∩ O), E y = |b y|) :
    ∀ᵐ x ∂(μ).restrict D, E x = |∑ i : Fin 3, bandCurlPair (N x) (e i) (L i x)| := by
  let B := fun (n : E3 → E3) x => ∑ i : Fin 3, bandCurlPair (n x) (e i) (L i x)
  have hl (x : D) : ∃ V : Set E3, IsOpen V ∧ x.val ∈ V ∧
      ∀ᵐ y ∂(μ).restrict (D ∩ V), E y = |B N y| := by
    obtain ⟨m,O,b,ho,hx,hmo,hi,hb,hE⟩ := ht x x.property
    have H := band_moment_curl_sign hs hc hn ho ⟨hd x.property,hx⟩ hmo
    obtain ⟨n,hc',hn',hsign,habs⟩ :
        ∃ n : E3 → E3, ContinuousOn n S ∧ (∀ y ∈ S, euclideanUnitNormal S y (n y)) ∧
          m =ᶠ[𝓝[S] x.val] n ∧ ∀ y, |B n y| = |B N y| := by
      rcases H with h | h
      · exact ⟨N,hc,hn,h,fun _ => rfl⟩
      refine ⟨-N,hc.neg,band_moment_curl_neg hn,h,?_⟩
      intro y
      simp only [B,Pi.neg_apply,band_curl_pair,← tubeCrossL_apply,map_neg,neg_apply,neg_neg,
        inner_neg_left,Finset.sum_neg_distrib,abs_neg]
    obtain ⟨A,hA,hA'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (hsign.and (he x x.property))
    obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hA (inter_mem (ho.mem_nhds hx) (hu.mem_nhds (hp.1 (hd x.property)))))
    let V := ball x.val r
    have hvo : V ⊆ O := fun _ h => (hV h).2.1
    have hk (a : E3 → ℝ) (ha : tsupport a ⊆ V) : IsCompact (S ∩ tsupport a) :=
      hp.isCompact_inter ((isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_tsupport _) (ha.trans ball_subset_closedBall)) (fun _ h => (hV (ha h)).2.2)
    obtain ⟨hb',ht'⟩ := band_moment_curl_test hs hs' hm hc' hn' hk hL
    have hu' : S ∩ V ⊆ S ∩ O := inter_subset_inter (Subset.refl _) hvo
    have hs' : D ∩ V ⊆ S ∩ V := inter_subset_inter hd (Subset.refl _)
    have hEq : ∀ᵐ y ∂(μ).restrict (S ∩ V), b y = B n y := by
      refine higher_div_unique isOpen_ball (hi.mono_set hu') (hb'.mono_set inter_subset_left)
        (hb.mono hvo) ht' ?_
      filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter
        (show IsOpen V from isOpen_ball).measurableSet)] with y hy
      obtain ⟨h₁,h₂⟩ := hA' (show y ∈ A ∩ S from ⟨(hV hy.2).1,hy.1⟩)
      simp only [bandCurlFlux,h₁,h₂]
    refine ⟨V,isOpen_ball,mem_ball_self hr,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hs'.trans hu') hE,
      ae_restrict_of_ae_restrict_of_subset hs' hEq] with y hy hy'
    rw [hy,hy',habs]
  choose V ho hx h using hl
  exact ae_restrict_of_open_cover ho (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩) h

end RemovableSingularityLean.Weights
