/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxErrorAE
public import RemovableSingularityLean.IntrinsicFlux.FluxAngularIntegral

/-!
# Integrating the two divergence moments on one shifted cell

§5. It suffices to compare radial integrals up to the
first tie for almost every angle. The domain, intrinsic error and
Jacobi density on the left are those of the same minimizing fan.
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

/-- The two defect terms from the turning estimate, before summing in the centers. -/
@[expose] noncomputable def fluxMoments (S : Set E3) (s f : E3 → ℝ) (x : E3) : ℝ≥0∞ :=
  let u := fluxError S s x
  E (f x ^ 2 * (|u| / s x + u ^ 2))

theorem flux_cell_turn {S U P : Set E3} {p a b : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    {j : Q → ℝ} {f : E3 → ℝ} {g : E3 → ℝ≥0∞} {C : ℝ≥0∞}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π)) :
    let l := k * R S d p / 20
    let s := fluxRadius S P d k
    let J := fluxParams S P d k p A
    let X := fun q => (A q).1
    0 < l →
    (∀ θ ∈ Ioc (-π) π,
      (∀ t ∈ Ico 0 (2*d), let L := fderiv ℝ X (t,θ)
        ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
        ⟪L (0,1), L (0,1)⟫ = j (t,θ) ^ 2 ∧ t/2 ≤ j (t,θ)) ∧
      ∃ T, T < 2*d ∧ (∀ t ∈ Ico 0 (2*d), s (X (t,θ)) = l + t ↔ t ≤ T) ∧
        ∀ t ∈ Ioo 0 T, fluxError S s (X (t,θ)) = fluxPolarError A l (t,θ)) →
    ContinuousOn f S →
    AEMeasurable (fun q => g (X q)) (volume.restrict J) →
    (∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∃ T, T < 2*d ∧
      (∀ t ∈ Ico 0 (2*d), s (X (t,θ)) = l + t ↔ t ≤ T) ∧
      (∫⁻ t in Ioc l T, fluxMoments S s f (X (t,θ)) * E (j (t,θ))) ≤
        C * ∫⁻ t in Ioc l T, g (X (t,θ)) * E (j (t,θ))) →
    (∫⁻ y in X '' J, fluxMoments S s f y ∂surfaceMeasure E3) ≤
      C * ∫⁻ y in X '' J, g y ∂surfaceMeasure E3 := by
  intro l s J X hl hfan hf hg hray
  have hz (θ) : (A (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hD := flux_params_sigma hs hp' hk hδ hA hz
  have hm : MeasurableSet J := by
    obtain ⟨K,hK,he⟩ := hD
    unfold J
    exact he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hsub : J ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have ht (q) (h : q ∈ J) : q.1 ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hsub h).1.1,(hsub h).1.2⟩
  have hc : ContinuousOn X J := fun q h =>
    (hA _ (ht q h) q.2).2.continuousAt.fst.continuousWithinAt
  have hf' : AEMeasurable (fun q => f (X q)) (volume.restrict J) :=
    (hf.comp hc (fun q h => (hA _ (ht q h) q.2).1.1)).aemeasurable hm
  have hs' : AEMeasurable (fun q => s (X q)) (volume.restrict J) :=
    ((continuous_const.add continuous_fst).continuousOn.congr
      (show Set.EqOn (fun q => s (X q)) (fun q => l + q.1) J from fun _ h => h.2)).aemeasurable hm
  have hu := flux_error_ae hD hl (fun θ h => (hfan θ h).2)
  refine flux_angular_integral (j := j) (f := fluxMoments S s f) (g := g)
    hs hp ho hδ hA h0 hinj hD hsub (fun _ h => flux_params_distance hs hPS hp' hk hδ hA hz h)
    (fun q h => (hfan q.2 h.1.2).1 q.1 ⟨(hsub h).1.1.le,(hsub h).1.2⟩) ?_ hg ?_
  · exact ((hf'.pow_const 2).mul
      (((continuous_abs.measurable.comp_aemeasurable hu).div hs').add (hu.pow_const 2))).ennreal_ofReal
  filter_upwards [hray] with θ hr hθ
  obtain ⟨T,hT,hstop,hle⟩ := hr hθ
  rw [(flux_params_slice (A := A) (P := P) (p := p) (k := k) hθ hT hl hstop).1]
  exact hle

end RemovableSingularityLean.IntrinsicFlux
