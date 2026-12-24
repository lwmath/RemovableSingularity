/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import RemovableSingularityLean.IntrinsicFlux.FluxStopRegular
import RemovableSingularityLean.IntrinsicFlux.FluxIncomingSpeed
import RemovableSingularityLean.IntrinsicFlux.FluxArc
import RemovableSingularityLean.IntrinsicFlux.FluxActive

/-!
# Speed of the endpoint along a regular interface

§5. A second incoming direction suffices
for transversality. Its center need not contribute to the integral.
The stopping time differentiates along the actual terminal curve.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_stop_speed {S P : Set E3} {d k l θ : ℝ} {C : Set (E3 → ℝ)}
    {A : Q → E3 × E3} {G : E3 → Q} {T : ℝ → ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hPS : P ⊆ S)
    (hA : MassFlowOn S A (Ioo 0 (2*d))) (ht : T θ ∈ Ioo 0 (2*d)) (hc : ContinuousAt T θ)
    (hG : FluxAngleChart S (fluxRadius S P d k) A (T θ,θ) G) :
    let s := fluxRadius S P d k
    let y := fun φ => (A (T φ,φ)).1
    let x := y θ
    let e := (A (T θ,θ)).2
    (∀ᶠ φ in 𝓝 θ, y φ ∈ fluxInterface S s ∧ s (y φ) = l + T φ) →
    ¬ fluxVertex S s x → C.Finite →
    (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) →
    (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ z in 𝓝[S] x, fluxArrival S d k p u z) →
    (∀ᶠ z in 𝓝[S] x, (∃ u ∈ C, s z = u z) ∧ ∀ u ∈ C, ContDiffAt ℝ 2 u z ∧
      ‖gapBaseGradient S u z‖ = 1 ∧ s z ≤ u z) →
    ContDiffAt ℝ 1 T θ ∧ ContDiffAt ℝ 1 y θ ∧ deriv y θ ≠ 0 ∧
      ⟪e,deriv y θ⟫ = deriv T θ ∧ ‖deriv T θ‖ ≤ ‖deriv y θ‖ ∧
      ∃ v ∈ fluxIncoming S s x, e ≠ v ∧
        ‖e - v‖ / 2 * ‖deriv y θ‖ = ‖fderiv ℝ (fun q => (A q).1) (T θ,θ) (0,1)‖ := by
  intro s y x e hnear hn hC hu ha hm
  have hi : x ∈ fluxInterface S s := hnear.self_of_nhds.1
  obtain ⟨γ,h₀,hγ,hγ',hr,hmem,z,hz,hz₀,_,hback⟩ :=
    flux_arc hs hi.1 hC hu hm (flux_active hs hd hk hPS hC ha hm) hi hn
  have hS : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ S := hmem.mono fun _ h => h.1.1
  obtain ⟨_,hGc,hGi,_,_,he,hangle⟩ := hG
  have hv : ∃ v ∈ fluxIncoming S s x, e ≠ v := by
    obtain ⟨a,ha,b,hb,hab⟩ := Set.not_subsingleton_iff.mp hi.2
    by_cases h : e = a
    · exact ⟨b,hb,h.symm ▸ hab⟩
    exact ⟨a,ha,h⟩
  obtain ⟨v,hv,hne⟩ := hv
  have hγd := hγ.differentiableAt (by decide)
  have hrd := hr.differentiableAt (by decide)
  obtain ⟨hvt,hvn,hvd⟩ := flux_incoming_speed hs hd hk hPS hC ha hm hv h₀ hγd hrd hS
  let α := fun r => (G (γ r)).2
  have hj : |deriv α 0| * ‖fderiv ℝ (fun q => (A q).1) (T θ,θ) (0,1)‖ =
      ‖e - v‖ / 2 * ‖deriv γ 0‖ :=
    (hangle h₀ hγd hrd hS).2 v hvt hvn hvd hne
  have hα : deriv α 0 ≠ 0 := by
    intro hz
    rw [hz,abs_zero,zero_mul] at hj
    exact (mul_pos (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      (norm_pos_iff.mpr hγ')).ne hj
  have hpair : Tendsto (fun φ => (T φ,φ)) (𝓝 θ) (𝓝 (T θ,θ)) :=
    (hc.prodMk continuousAt_id).tendsto
  obtain ⟨hT,hy⟩ := flux_stop_regular (s := s) (l := l) hA ht hc
    ((hnear.and (hpair.eventually hGi)).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    h₀ hγ hr hz hz₀ hback (by rw [h₀]; exact hGc) hα
  have hdT : HasDerivAt (s ∘ y) (deriv T θ) θ :=
    ((hT.differentiableAt one_ne_zero).hasDerivAt.const_add l).congr_of_eventuallyEq
      (hnear.mono fun _ h => h.2)
  have hdot : ⟪e,deriv y θ⟫ = deriv T θ :=
    (hangle (γ := y) (t := θ) rfl hy.differentiableAt hdT.differentiableAt
      (hnear.mono fun _ h => h.1.1)).1.trans hdT.deriv
  refine ⟨hT,((hA _ ht θ).2.comp θ (f := fun φ => (T φ,φ))
    (hT.prodMk contDiffAt_id)).fst,?_,hdot,?_,v,hv,hne,?_⟩
  · rw [hy.deriv]
    exact smul_ne_zero (inv_ne_zero hα) hγ'
  · rw [← hdot]
    exact (norm_inner_le_norm e _).trans (by rw [show ‖e‖ = 1 from he,one_mul])
  · rw [hy.deriv,norm_smul,Real.norm_eq_abs,abs_inv]
    change ‖e - v‖ / 2 * (|deriv α 0|⁻¹ * ‖deriv γ 0‖) = _
    rw [mul_left_comm,← hj,inv_mul_cancel_left₀ (abs_ne_zero.mpr hα)]

end RemovableSingularityLean.IntrinsicFlux
