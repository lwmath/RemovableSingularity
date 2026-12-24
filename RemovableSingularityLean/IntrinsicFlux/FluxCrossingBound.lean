/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelFiber
public import RemovableSingularityLean.IntrinsicFlux.FluxCrossingTrace
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Variation of the radius on a regular interface arc

§5. Use a recovered terminal direction at the point.
Its pairing with the velocity is the radial derivative, even when
the two arrivals have the same center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_crossing_speed {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hsel : FluxTurnSelection S V K H d k P A T) :
    let s := fluxRadius S P d k
    ∀ (γ : ℝ → E3) (t : ℝ), γ t ∈ fluxInterface S s → ¬ fluxVertex S s (γ t) →
      closedBall (γ t) (13/4*d) ⊆ V →
      DifferentiableAt ℝ γ t → DifferentiableAt ℝ (s ∘ γ) t → (∀ᶠ u in 𝓝 t, γ u ∈ S) →
      |deriv (s ∘ γ) t| ≤ ‖deriv γ t‖ := by
  intro s γ t hx hn hb hg hd hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨G,hG,_⟩,⟨_,_,_,_,hpair⟩,_⟩ := hsel
  obtain ⟨q,r,_,hF⟩ := ((hpair _ hx hb).2 hn).1
  have hq : q ∈ {z ∈ fluxContributing S P V d k ×ˢ Ioc (-π) π |
      (fluxEndpoint A T z).1 = γ t} := by rw [hF]; simp
  obtain ⟨_,_,_,_,_,hu,he⟩ := hG q hq.1
  rw [← (he hq.2.symm hg hd hm).1]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hu,one_mul])

/-- Jump contribution at a regular level, including all buffered corners. -/
@[expose] noncomputable def fluxCrossingMass (S V : Set E3) (s f : E3 → ℝ)
    (d r : ℝ) : ℝ≥0∞ :=
  ∑' x : fluxLevelCorners S V s d r,
    E (f x ^ 2 / s x * Metric.diam (fluxIncoming S s x))

theorem flux_crossing_bound {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hb : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let N := fluxCrossingMass S V s f d
    AEMeasurable N volume ∧
      (∫⁻ r, N r) ≤ fluxTraceSum Z A T (fun x => f x ^ 2 / s x) ∧
      fluxTraceSum Z A T (fun x => f x ^ 2 / s x) < ⊤ := by
  intro Z s N
  let M := {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0}
  let w := fun x => E (f x ^ 2 / s x * Metric.diam (fluxIncoming S s x))
  let L := fun r => ∑' x : {x ∈ M | s x = r}, w x
  have hc := flux_level_fiber hs hproper ho hd hk hsel
  have hs' := flux_crossing_speed hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
  have hj := (ht hf hb).1
  obtain ⟨hm,hL⟩ := flux_crossing_trace hj hf.continuousOn (fun γ t hx =>
    hs' γ t hx.1 hx.2.1 (hb _ hx.1.1 hx.2.2))
  have he : N =ᵐ[volume] L := by
    filter_upwards [hc] with r hr
    change (∑' x : fluxLevelCorners S V s d r, w x) = ∑' x : {x ∈ M | s x = r}, w x
    rw [tsum_subtype,tsum_subtype]
    apply tsum_congr
    intro x
    by_cases h : f x = 0
    · simp [w,h,Set.indicator]
    have hi : x ∈ fluxLevelCorners S V s d r ↔ x ∈ {x ∈ M | s x = r} :=
      ⟨fun hx => ⟨⟨hx.1,(hr.2.2 x hx).1,h⟩,hx.2.1⟩,
       fun hx => ⟨hx.1.1,hx.2,hb _ hx.1.1.1 h⟩⟩
    by_cases hx : x ∈ fluxLevelCorners S V s d r
    · rw [indicator_of_mem hx,indicator_of_mem (hi.mp hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem (mt hi.mpr hx)]
  exact ⟨hm.congr he.symm,(lintegral_congr_ae he).trans_le hL,hj.2.1⟩

end RemovableSingularityLean.IntrinsicFlux
