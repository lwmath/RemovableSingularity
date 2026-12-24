/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArrival
public import RemovableSingularityLean.IntrinsicFlux.FluxTieRepresentative
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two signed values at a regular interface

§7. Subtract the continuous profile from the adjusted
profile. The two tangents have opposite signs and norm equal to
twice the reciprocal of the incoming jump.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux Real
open scoped RealInnerProductSpace

private theorem band_moment_tie_bound {n b c Y : E3}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ht : ⟪n,b⟫ = 0) (ht' : ⟪n,c⟫ = 0) (hne : b ≠ c)
    {t : ℝ} (ht₀ : 0 < t) (f u v : ℝ) :
    |f^2 * (u/t-1) * ⟪tubeCross n Y,fluxTieTangent n b c⟫ +
      f^2 * (v/t-1) * ⟪tubeCross n Y,fluxTieTangent n c b⟫| ≤
      2 * (f^2 * ‖Y‖ * (|u-v|/t/‖b-c‖)) := by
  have hw : ‖tubeCross n Y‖ ≤ ‖Y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [tubeCross_norm_sq,hn,one_pow,one_mul]
    exact sub_le_self _ (sq_nonneg _)
  have he : |⟪tubeCross n Y,fluxTieTangent n b c⟫| ≤ ‖Y‖ * (2/‖b-c‖) := by
    rw [← (flux_tie_norm hn hb hc ht ht' hne).2]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [flux_tie_reverse n b c,inner_neg_right,mul_neg,← sub_eq_add_neg,← sub_mul,← mul_sub,
    sub_sub_sub_cancel_right,← sub_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_div,abs_of_pos ht₀]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem band_moment_tie {S P : Set E3} {ν : E3 → E3}
    (hs : embedded_surface S)
    (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (F : E3 → E3 → ℝ) (Y : E3 → E3) (f : E3 → ℝ) (d k : ℝ)
    {ψ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ t) :
    let s := fluxRadius S P d k
    let r := fun x v => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio F S x v)
    ∃ u : E3 → E3 → ℝ, (∀ x b, f x = 0 → u x b = 0) ∧
      ∀ x ∈ S, ¬ fluxVertex S s x →
      ∀ b ∈ fluxIncoming S s x, ∀ c ∈ fluxIncoming S s x, b ≠ c →
        |u x b + u x c| ≤ 2*(f x ^ 2 * ‖Y x‖ * bandMomentJump F S P d k ψ x) ∧
        u x b = f x^2 * (ψ (r x b)/ψ (s x)-1) * ⟪tubeCross (ν x) (Y x),fluxTieTangent (ν x) b c⟫ := by
  intro s r
  have hex (x b : E3) (h : ∃ c ∈ fluxIncoming S s x, b ≠ c) :
      ∃ c ∈ fluxIncoming S s x, b ≠ c := h
  choose! v hv hv' using hex
  let u := fun x b => f x^2 * (ψ (r x b)/ψ (s x)-1) *
    ⟪tubeCross (ν x) (Y x),fluxTieTangent (ν x) b (v x b)⟫
  refine ⟨u,fun x b hx => by simp [u,hx],?_⟩
  intro x hx hn b hb c hc hne
  have ho {b c} (hb : b ∈ fluxIncoming S s x) (hc : c ∈ fluxIncoming S s x)
      (hne : b ≠ c) : v x b = c := by
    have h : ∃ c ∈ fluxIncoming S s x, b ≠ c := ⟨c,hc,hne⟩
    by_contra hne'
    exact hn ⟨b,hb,v x b,hv x b h,c,hc,hv' x b h,hne,hne'⟩
  have he : fluxIncoming S s x = {b,c} := by
    refine Subset.antisymm ?_ (insert_subset hb (singleton_subset_iff.mpr hc))
    intro z hz
    by_contra h
    exact hn ⟨b,hb,c,hc,z,hz,hne,fun e => h (e ▸ mem_insert _ _),
      fun e => h (e ▸ mem_insert_of_mem _ (mem_singleton _))⟩
  obtain ⟨g,hg,hνg⟩ := flux_normal_chart hs hx (hν x hx).1 (hν x hx).2
  obtain ⟨hb',ht⟩ := flux_incoming_frame hs hg hb
  obtain ⟨hc',ht'⟩ := flux_incoming_frame hs hg hc
  unfold u
  rw [ho hb hc hne,ho hc hb hne.symm]
  refine ⟨?_,rfl⟩
  have hj : bandMomentJump F S P d k ψ x = |ψ (r x b)-ψ (r x c)|/ψ (s x)/‖b-c‖ := by
    change Metric.diam ((fun z => ψ (r x z)) '' fluxIncoming S s x) / ψ (s x) /
      Metric.diam (fluxIncoming S s x) = _
    rw [he,image_pair,Metric.diam_pair,Metric.diam_pair,Real.dist_eq,dist_eq_norm]
  rw [hj,hνg.self_of_nhdsWithin hx]
  exact band_moment_tie_bound (gap_local_normal_eventually hg).self_of_nhds.2.1
    hb' hc' ht ht' hne (hψ _) _ _ _

end RemovableSingularityLean.Weights
