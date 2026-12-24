/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFanIncoming
import RemovableSingularityLean.IntrinsicFlux.FluxLabel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

/-!
# Polar parametrization of the intrinsic core circle

§5. The shifted minimum gives the intrinsic
distance at the core radius. The unique incoming velocity recovers
the initial angle, and the same fan covers every point of the circle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal Real

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_core_circle {S U P : Set E3} {p a b : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hk : 0 < k) (hd : 0 < d)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ, A (0, θ) = (p, rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hcov : ∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → fluxRadius S P d k y < 2 * d →
      ∃ T ∈ Ioo 0 (2 * d), ∃ φ ∈ Ioc (-π) π, (A (T, φ)).1 = y ∧ D S p y = E T) :
    let l := k * R S d p / 20
    let s := fluxRadius S P d k
    let γ := fun θ => (A (l, θ)).1
    2 * l < 2 * d →
    (∀ θ ∈ Ioc (-π) π, s (γ θ) = l + l ∧ fluxIncoming S s (γ θ) = {(A (l, θ)).2}) →
    BijOn γ (Ioc (-π) π) {x ∈ S | D S p x = E l} ∧
      ∀ θ ∈ Ioc (-π) π, HasDerivAt γ (fderiv ℝ (fun y => (A y).1) (l, θ) (0, 1)) θ := by
  intro l s γ hsmall hmin
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have hl₂ : l < 2 * l := by rw [two_mul]; exact lt_add_of_pos_right _ hl
  have ht : l ∈ Ioo 0 (2 * d) := ⟨hl, hl₂.trans hsmall⟩
  have hi : l ∈ Ioo (-δ) (2 * d) := ⟨(neg_lt_zero.mpr hδ).trans hl, ht.2⟩
  refine ⟨BijOn.mk ?_ ?_ ?_, ?_⟩
  · intro θ hθ
    have hr : (fluxEnvelope S P d k (γ θ)).toReal = l + l := (hmin θ hθ).1
    have hf : fluxEnvelope S P d k (γ θ) ≠ ⊤ := by
      intro h
      rw [h, ENNReal.toReal_top] at hr
      exact (add_pos hl hl).ne hr
    have he : fluxEnvelope S P d k (γ θ) = E (l + l) :=
      (ENNReal.ofReal_toReal hf).symm.trans (congrArg E hr)
    exact ⟨(hA l hi θ).1.1, (flux_prefix hs hPS hp' hk hδ hA (Ioo_subset_Ico_self ht)
      (congrArg Prod.fst (h0 θ)) he l (right_mem_Icc.mpr hl.le)).1⟩
  · intro θ hθ φ hφ he
    have hv : (A (l, θ)).2 = (A (l, φ)).2 := by
      apply singleton_eq_singleton_iff.mp
      rw [← (hmin θ hθ).2, ← (hmin φ hφ).2, he]
    exact congrArg Prod.snd (flux_label (q := (l, θ)) (w := (l, φ))
      hs hp ho hδ hA h0 hinj hθ hφ ht rfl (Prod.ext he hv))
  · rintro y ⟨_, hy⟩
    have hne : y ≠ p := by
      rintro rfl
      rw [intrinsicEDist_self (hPS hp')] at hy
      exact (ENNReal.ofReal_pos.mpr hl).ne hy
    have hm := (flux_core_unique hs hPS hd hk hsep hp'
      (hy.trans_le (ENNReal.ofReal_le_ofReal hl₂.le))).1
    have hf : fluxEnvelope S P d k y < ⊤ := by
      rw [hm, fluxCost, hy]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    have hr : s y = l + l := flux_length hd hk hs (hPS hp') hm hl.le hy
    obtain ⟨T, hT, φ, hφ, hAφ, hD⟩ := hcov y hne hm hf
      (hr.trans_lt ((two_mul l).symm.trans_lt hsmall))
    have hTl := (ENNReal.ofReal_eq_ofReal_iff hT.1.le hl.le).mp (hD.symm.trans hy)
    rw [hTl] at hAφ
    exact ⟨φ, hφ, hAφ⟩
  · intro θ _
    have hθ : HasDerivAt (fun φ => (l, φ)) (0, 1) θ :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hX : DifferentiableAt ℝ (fun y => (A y).1) (l, θ) :=
      ((hA l hi θ).2.differentiableAt one_ne_zero).fst
    exact hX.hasFDerivAt.comp_hasDerivAt θ hθ

end RemovableSingularityLean.IntrinsicFlux
