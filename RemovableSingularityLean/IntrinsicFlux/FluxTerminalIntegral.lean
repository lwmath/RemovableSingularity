/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalEnergy
public import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import RemovableSingularityLean.IntrinsicFlux.FluxStarMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxEnergyAE
import RemovableSingularityLean.IntrinsicFlux.FluxPolarGradient
import RemovableSingularityLean.IntrinsicFlux.FluxGradientMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxTraceIntegral

/-!
# Integrating a terminal trace over the angular variable

§5. On the minimizing domain the radius is the affine
shift of the time coordinate. The moving supremum is measurable there.
No regularity of the terminal time is required for this bound.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

theorem flux_terminal_integral {S U P : Set E3} {p a b : E3} {d k δ u : ℝ} {A : Q → E3 × E3}
    {j : Q → ℝ} {w : ℝ → ℝ≥0∞} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hk : 0 < k) (hd : 0 < d) (hu : u ∈ Ioc 0 (1/4))
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hf : LocallyLipschitzOn S f) :
    let s := fluxRadius S P d k
    let J := fluxParams S P d k p A
    let X := fun q => (A q).1
    (∀ q ∈ J, s (X q) ≤ 5/4 * R S d (X q)) →
    (∀ q ∈ J, ∃ G : E3 → Q, G (X q) = q ∧ ContDiffAt ℝ 1 G (X q) ∧
      ∀ᶠ y in 𝓝[S] (X q), X (G y) = y) →
    (∀ q ∈ J, let L := fderiv ℝ X q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j q ^ 2 ∧ q.1 / 2 ≤ j q) →
    (∀ θ ∈ Ioc (-π) π, (∀ᵐ t : ℝ, (t,θ) ∈ J →
        |deriv (fun r => f (X (r,θ))) t| ≤ ‖gapBaseGradient S f (X (t,θ))‖) →
      w θ ≤ E (4/(u/4)) *
        ∫⁻ t in {t | (t,θ) ∈ J}, fluxStarEnergy S s f u (X (t,θ)) * E (j (t,θ))) →
    E svAreaFactor * (∫⁻ θ in Ioc (-π) π, w θ) ≤
      E (4/(u/4)) * ∫⁻ y in X '' J, fluxStarEnergy S s f u y ∂surfaceMeasure E3 := by
  intro s J X hb hreg hj hray
  let l := k * R S d p / 20
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have hz (θ) : (A (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hσ := flux_params_sigma hs hp' hk hδ hA hz
  have hm : MeasurableSet J := by
    obtain ⟨K,hK,he⟩ := hσ
    unfold J
    exact he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hsub : J ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have hgram (q) (h : q ∈ J) : let L := fderiv ℝ X q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧ 0 < ⟪L (0,1), L (0,1)⟫ := by
    obtain ⟨ha,hb,hj,hlow⟩ := hj q h
    exact ⟨ha,hb,(sq_pos_of_pos ((half_pos (hsub h).1.1).trans_le hlow)).trans_eq hj.symm⟩
  refine flux_trace_integral (j := j) (g := fluxStarEnergy S s f u) (w := w) hs hp ho
    hδ hA h0 hinj hσ hsub (fun _ h => flux_params_distance hs hPS hp' hk hδ hA hz h) hj ?_ ?_
  · have ht (q) (h : q ∈ J) : q.1 ∈ Ioo (-δ) (2*d) :=
      ⟨(neg_lt_zero.mpr hδ).trans (hsub h).1.1,(hsub h).1.2⟩
    have hc : ContinuousOn X J :=
      fun q h => (hA _ (ht q h) q.2).2.continuousAt.fst.continuousWithinAt
    have hi : MapsTo X J S := fun q h => (hA _ (ht q h) q.2).1.1
    have hr : ContinuousOn (fun q => s (X q)) J :=
      (continuousOn_const.add continuousOn_fst).congr (fun _ h => h.2)
    have hstar := flux_star_measurable hs hd hu hm hc hi hr (fun q h =>
      ⟨(add_pos hl (hsub h).1.1).trans_eq h.2.symm,hb q h⟩)
    have hdiff := flux_polar_gradient hs hδ hA hm hsub hf hreg
    have hg := flux_gradient_measurable hs hδ hA hm hsub hgram (f := f) (hdiff.mono fun _ h => h.1)
    have htest : AEMeasurable (f ∘ X) (volume.restrict J) :=
      (hf.continuousOn.comp hc hi).aemeasurable hm
    exact ((hg.pow_const 2).add ((hstar.pow_const 2).mul (htest.pow_const 2))).ennreal_ofReal
  filter_upwards [(flux_energy_ae hs hδ hA hm hsub hgram hf hreg).2] with θ h hθ
  exact hray θ hθ h

end RemovableSingularityLean.IntrinsicFlux
