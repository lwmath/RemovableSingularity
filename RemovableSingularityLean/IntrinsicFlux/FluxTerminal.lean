/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBackward
public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesic
import Mathlib.Tactic.Linarith

/-!
# Distinct terminal vectors at a tie

§5. Backward uniqueness identifies the nearer center on the
other minimizing segment. Strict minimality at the center then fixes
the common starting point and the travel time, even at a self-tie.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S P U : Set E3} {γ β V W : ℝ → E3} {a b d₁ d₂ r₁ r₂ d k : ℝ}

theorem flux_terminal (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : γ 0 ∈ P) (hq : β 0 ∈ P)
    (hγ : ∀ t ∈ Ioo (-d₁) r₁, MassUnitAt S γ V t)
    (hβ : ∀ t ∈ Ioo (-d₂) r₂, MassUnitAt S β W t)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : a ∈ Ico 0 r₁) (hb : b ∈ Ico 0 r₂)
    (hm : ∀ t ∈ Icc 0 a, fluxEnvelope S P d k (γ t) = fluxCost S d k (γ 0) (γ t))
    (hn : ∀ t ∈ Icc 0 b, fluxEnvelope S P d k (β t) = fluxCost S d k (β 0) (β t))
    (he : D S (γ 0) (γ a) = E a) (hf : D S (β 0) (β b) = E b)
    (hx : γ a = β b) (hv : V a = W b) :
    γ 0 = β 0 ∧ a = b ∧ EqOn γ β (Icc 0 a) ∧ EqOn V W (Icc 0 a) := by
  have hc {p q : E3} (hp : p ∈ P) (hq : q ∈ P)
      (hm : fluxEnvelope S P d k q = fluxCost S d k p q) : p = q := by
    have hz : D S q q ≤ E (2 * (k * R S d q / 20)) :=
      (intrinsicEDist_self (hPS hq)).trans_le bot_le
    obtain ⟨hl,hu⟩ := flux_core_unique hs hPS hd hk hsep hq hz
    by_contra hne
    exact (hu p hp hne).ne (hl.symm.trans hm)
  have hu := flux_backward hs hprop ho hγ hβ hd₁ hd₂ ha hb hx hv
  have h0 : γ 0 = β 0 := by
    rcases le_total b a with h|h
    · have ht : a - b ∈ Icc 0 a := ⟨sub_nonneg.mpr h,sub_le_self _ hb.1⟩
      have hy := (hu (a - b) ht (by simp)).1
      rw [sub_self] at hy
      exact hc hp hq (by rw [← hy]; exact hm _ ht)
    · have ht : b - a ∈ Icc 0 b := ⟨sub_nonneg.mpr h,sub_le_self _ ha.1⟩
      have hy := (hu 0 (left_mem_Icc.mpr ha.1) (by linarith only [h])).1
      rw [zero_sub, neg_sub] at hy
      exact (hc hq hp (by rw [hy]; exact hn _ ht)).symm
  have hab : a = b := by
    rw [h0,hx,hf] at he
    exact ((ENNReal.ofReal_eq_ofReal_iff hb.1 ha.1).mp he).symm
  subst b
  simp only [sub_self,sub_zero] at hu
  exact ⟨h0,rfl,fun _ ht => (hu _ ht ht.1).1,fun _ ht => (hu _ ht ht.1).2⟩

end RemovableSingularityLean.IntrinsicFlux
