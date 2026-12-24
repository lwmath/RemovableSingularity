/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxFrames
public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxPolarGradient
import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import Mathlib.Tactic.NormNum

/-!
# Differential data on a selected polar cell

§5. Local polar inverses transfer almost-everywhere
differentiability to the surface. The prescribed normal and the unit
radial velocity determine a tangent frame over the half ball.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_turn_differential {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) :
    let X := fun z => (A p z).1
    let N := ν ∘ X
    let e := fun z => fluxOrientedFrame (N z) (A p z).2
    let I := fluxParams S P d k p (A p)
    ∀ᵐ q ∂volume.restrict I, DifferentiableWithinAt ℝ f S (X q) ∧ DifferentiableAt ℝ X q ∧
      (∀ᶠ z in 𝓝 q, X z ∈ S) ∧ X q ∈ S ∩ closedBall (0 : E3) (1/2) ∧
      ((X q,N q),e q) ∈ fluxFrames ∧ ‖fderiv ℝ X q (1,0)‖ = 1 ∧
      ContDiffAt ℝ 1 (A p) q ∧ ContDiffAt ℝ 1 N q := by
  intro X N e I
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩ := (hfan p hp).1
  have hz (θ) : (A p (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  obtain ⟨_,_,_,hinv⟩ :=
    flux_regular_jacobi hs hproper ho hpos hδ hd hd' hG hsmall hA h0 ha hb hab hGauss
  have hm : MeasurableSet I := by
    obtain ⟨J,hJ,he⟩ := flux_params_sigma hs hp.1 hk hδ hA hz
    unfold I
    exact he ▸ MeasurableSet.iUnion fun n => (hJ n).measurableSet
  have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num : (0 : ℝ) < 20)
  have hsub : I ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have hreg (q) (hq : q ∈ I) : ∃ Z : E3 → Q, Z (X q) = q ∧ ContDiffAt ℝ 1 Z (X q) ∧
      ∀ᶠ y in 𝓝[S] (X q), X (Z y) = y := by
    obtain ⟨_,Z,hZ,hc,_,hy⟩ := hinv q (hsub hq).1
    exact ⟨Z,hZ,hc,hy.mono fun _ h => h.2⟩
  filter_upwards [ae_restrict_mem hm,flux_polar_gradient hs hδ hA hm hsub hf hreg] with q hq hdif
  have ht := (hsub hq).1
  have hi : q.1 ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  obtain ⟨hu,hc⟩ := hA _ hi q.2
  obtain ⟨hX,_,hγ,_,_,hv⟩ := hA.position hi q.2
  obtain ⟨hx,hN⟩ := flux_fan_normal (q := q) hs hν hδ hd' hpos hA hz ht
  refine ⟨hdif.1,hX.differentiableAt one_ne_zero,?_,hx,?_,(congrArg norm hv).trans hu.2.1,hc,hN⟩
  · filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)]
      with z hz'
    exact (hA z.1 hz' z.2).1.1
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx.1 (hν _ hx).1 (hν _ hx).2
  have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨he₀,he₁⟩ := flux_oriented_frame hn hu.2.1 (flux_unit_normal hs hg hu hγ).1
  have heq : N q = gapLocalNormal g (X q) := he.self_of_nhdsWithin hx.1
  unfold e
  rw [heq]
  exact flux_frames_mem hx.2 hn he₀ he₁

end RemovableSingularityLean.IntrinsicFlux
