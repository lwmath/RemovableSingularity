/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArrival
import RemovableSingularityLean.IntrinsicFlux.FluxBackward
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Linarith

/-!
# Coincident arrivals have the same center

§5. Backward uniqueness makes the final portions of the rays
coincide. The remaining length is the difference of the offsets,
strictly less than the separation of two distinct centers.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

private theorem flux_backward_distance {S U : Set E3} {γ β V W : ℝ → E3}
    {δ ε a b d : ℝ} (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U)
    (hγ : ∀ t ∈ Ioo (-δ) (2 * d), MassUnitAt S γ V t)
    (hβ : ∀ t ∈ Ioo (-ε) (2 * d), MassUnitAt S β W t)
    (hδ : 0 < δ) (hε : 0 < ε) (ha : a ∈ Ioo 0 (2 * d)) (hb : b ∈ Ioo 0 (2 * d))
    (hx : γ a = β b) (hv : V a = W b) (hab : b ≤ a) :
    D S (γ 0) (β 0) ≤ E (a - b) := by
  have ht : a - b ∈ Icc 0 a := ⟨sub_nonneg.mpr hab,sub_le_self _ hb.1.le⟩
  have he := (flux_backward hs hprop ho hγ hβ hδ hε ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩ hx hv
    (a - b) ht (sub_nonneg.mpr le_rfl)).1
  rw [sub_self] at he
  rw [← he]
  exact mass_unit_distance ht.1 fun t h => hγ t
    ⟨(neg_lt_zero.mpr hδ).trans_le h.1,(h.2.trans ht.2).trans_lt ha.2⟩

theorem flux_arrival_center {S P U : Set E3} {p q x : E3} {u v : E3 → ℝ} {d k : ℝ}
    (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : p ∈ P) (hq : q ∈ P) (hu : fluxArrival S d k p u x) (hv : fluxArrival S d k q v x)
    (he : u x = v x) (hg : gapBaseGradient S u x = gapBaseGradient S v x) : p = q := by
  obtain ⟨δ,a,γ,V,hδ,ha,hγ,hp₀,hx₁,hu₁,hv₁⟩ := hu
  obtain ⟨ε,b,β,W,hε,hb,hβ,hq₀,hx₂,hu₂,hv₂⟩ := hv
  have hx := hx₁.trans hx₂.symm
  rw [hu₁,hu₂] at he
  rw [hv₁,hv₂] at hg
  have hdist : D S p q ≤ E |a - b| := by
    rw [← hp₀,← hq₀]
    rcases le_total b a with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact flux_backward_distance hs hprop ho hγ hβ hδ hε ha hb hx hg h
    rw [intrinsicEDist_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact flux_backward_distance hs hprop ho hβ hγ hε hδ hb ha hx.symm hg.symm h
  have h₁ := mul_pos hk (cappedRadius_pos hs hd (hPS hp))
  have h₂ := mul_pos hk (cappedRadius_pos hs hd (hPS hq))
  have hlt : |a - b| < k * R S d p + k * R S d q := by
    rw [abs_lt]
    constructor <;> linarith only [he,h₁,h₂]
  by_contra hne
  exact hlt.not_ge ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
    ((hsep p hp q hq hne).trans hdist))

end RemovableSingularityLean.IntrinsicFlux
