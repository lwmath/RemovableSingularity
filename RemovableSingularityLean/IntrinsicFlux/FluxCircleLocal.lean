/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnErrorBound
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.Tactic.Linarith

/-!
# Local frame on the selected fan

§5. Work with a differentiable local extension
of the oriented pair. Along nearby polar parameters it agrees
with the prescribed normal and the actual velocity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_circle_local {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {θ t : ℝ} (hθ : θ ∈ Ioc (-π) π)
    (ht : t ∈ Ioo (k * cappedRadius S d p / 20) (T p θ)) :
    let x := (A p (t,θ)).1
    let s := fluxRadius S P d k
    let h := |fluxError S s x| + gapBaseCurvature S x
    h ≤ 14 / s x ∧ ∃ E : Fin 2 → E3 → E3,
      (∀ᶠ q in 𝓝 (t,θ), ∀ i,
        E i (A p q).1 = fluxOrientedFrame (ν (A p q).1) (A p q).2 i) ∧
      (∀ i, DifferentiableAt ℝ (E i) x) ∧
      ∀ i : Fin 2, ‖D (E i) x (E 1 x) - (1/s x) • ![E 1 x,-E 0 x] i‖ ≤ h := by
  intro x s h
  let l := k * cappedRadius S d p / 20
  obtain ⟨hx,hu⟩ := flux_turn_error_bound hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
    hp θ hθ t ht
  obtain ⟨hsx,hA'⟩ := (flux_turn_curvature hs hsel).2.1 _ hx
  have hk' : gapBaseCurvature S x ≤ 8 / s x :=
    (le_div_iff₀ hsx).mpr (by unfold x; linarith only [hsx,hA'])
  refine ⟨(add_le_add hu hk').trans_eq (by rw [← add_div]; norm_num [s,x]),?_⟩
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  obtain ⟨hT,hrad,_,_,herr⟩ := hstop θ hθ
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have ht' : t ∈ Ioo 0 (2*d) := ⟨hl.trans ht.1,ht.2.trans hT.2⟩
  have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  obtain ⟨j,m,hjac,hi⟩ := flux_regular_jacobi hs hproper ho hpos hδ hd hd' hG hsmall
    hA h0 ha hb hab hGauss
  obtain ⟨hball,G',hg,hc,hi',hback⟩ := hi (t,θ) ht'
  obtain ⟨g,hg',hn⟩ := flux_normal_chart hs hx.1 (hν x ⟨hx.1,hball⟩).1 (hν x ⟨hx.1,hball⟩).2
  obtain ⟨hdiff,hest⟩ := flux_circle_frame (j := fun r => j (r,θ)) (m := fun r => m (r,θ))
    hs hproper ho hδ hA ht' hc hg hi' (hjac θ) hback hg' l
  refine ⟨fluxPolarFrame (A p) G' g,?_,hdiff,?_⟩
  · have hh : t ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans ht'.1,ht'.2⟩
    have hm : Tendsto (fun q => (A p q).1) (𝓝 (t,θ)) (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hA t hh θ).2.continuousAt.fst,
        (continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hh)).mono
          fun q hq => (hA _ hq q.2).1.1⟩
    filter_upwards [hi',hm.eventually hn] with q hq hνq i
    unfold fluxPolarFrame
    rw [hq,hνq]
  intro i
  unfold h x s
  rw [herr t ⟨ht'.1,ht.2⟩,(hrad t (Ioo_subset_Ico_self ht')).mpr ht.2.le]
  exact hest i

end RemovableSingularityLean.IntrinsicFlux
