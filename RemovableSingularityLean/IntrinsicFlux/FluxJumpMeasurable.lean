/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDoubleJump
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurability of the jump on a regular arc

§5. On each measurable piece, the two continuous
angle labels give continuous velocities since their terminal times are
the shifted radius along the arc minus constant offsets. Thus the
diameter of the incoming velocities is measurable on the whole arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature MeasureTheory
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_jump_measurable {S Z : Set E3} {s : E3 → ℝ} {γ : ℝ → E3} {I : Set ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ} {δ l : E3 → ℝ} {d : ℝ}
    (htr : FluxArcTransfer S Z s A T) (hδ : ∀ p ∈ Z, 0 < δ p)
    (hA : ∀ p ∈ Z, MassFlowOn S (A p) (Ioo (-δ p) (2*d)))
    (ht : ∀ p ∈ Z, ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ioo 0 (2*d) ∧
      s (A p (T p θ,θ)).1 = l p + T p θ)
    (hI : MeasurableSet I) (hn : I.Nonempty) (hγ : InjOn γ I)
    (hg : ∀ t ∈ I, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
      DifferentiableAt ℝ (s ∘ γ) t ∧ ∀ᶠ u in 𝓝 t, γ u ∈ S) :
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    (∀ t ∈ I,
      let F := {q ∈ J | (Y q).1 = γ t}
      BijOn (fun q => (Y q).2) F (fluxIncoming S s (γ t)) ∧
      ∃ q r, q ≠ r ∧ F = {q,r}) →
    Measurable (I.domRestrict fun t => Metric.diam (fluxIncoming S s (γ t))) := by
  intro Y J h
  obtain ⟨B,p,p',a,b,he,_,hB⟩ := htr hI hn hγ hg (fun t hi => by
    obtain ⟨q,r,hne,he⟩ := (h t hi).2
    have hq : q ∈ {q ∈ J | (Y q).1 = γ t} := by rw [he]; simp
    have hr : r ∈ {q ∈ J | (Y q).1 = γ t} := by rw [he]; simp
    exact ⟨q,hq.1,r,hr.1,hne,hq.2,hr.2⟩)
  have hvel (r : E3) (hr : r ∈ Z) (α : ℝ → ℝ) {C : Set ℝ} (hC : C ⊆ I)
      (hα : ContinuousOn α C)
      (hl : ∀ t ∈ C, α t ∈ Ioc (-π) π ∧ (Y (r,α t)).1 = γ t) :
      ContinuousOn (fun t => (Y (r,α t)).2) C := by
    have hc : ContinuousOn (s ∘ γ) C := fun t hi =>
      (hg t (hC hi)).2.2.1.continuousAt.continuousWithinAt
    have htime : ContinuousOn (fun t => T r (α t)) C := by
      refine (hc.sub (continuousOn_const (c := l r))).congr ?_
      intro t hi
      obtain ⟨hθ,hx⟩ := hl t hi
      change (A r (T r (α t),α t)).1 = γ t at hx
      change T r (α t) = s (γ t) - l r
      rw [← hx,(ht r hr _ hθ).2,add_sub_cancel_left]
    intro t hi
    have hu := (ht r hr (α t) (hl t hi).1).1
    have ha := (hA r hr _ ⟨(neg_lt_zero.mpr (hδ r hr)).trans hu.1,hu.2⟩ (α t)).2
    exact ha.continuousAt.snd.comp_continuousWithinAt (f := fun u => (T r (α u),α u))
      ((htime.prodMk hα) t hi)
  let g := fun t => Metric.diam (fluxIncoming S s (γ t))
  have hcont (n : ℕ) : ContinuousOn g (B n) := by
    obtain ⟨hp,hp',_,ha,hb,hl,_⟩ := hB n
    have hsub : B n ⊆ I := he ▸ subset_iUnion B n
    have h₁ := hvel (p n) hp (a n) hsub ha
      (fun t hi => ⟨(hl t hi).1.2,(hl t hi).2.2.2.1⟩)
    have h₂ := hvel (p' n) hp' (b n) hsub hb
      (fun t hi => ⟨(hl t hi).2.1.2,(hl t hi).2.2.2.2⟩)
    refine (h₁.sub h₂).norm.congr ?_
    intro t hi
    exact (flux_double_jump (h t (hsub hi)).1 (h t (hsub hi)).2 (hl t hi).1 (hl t hi).2.1
      (hl t hi).2.2.1 (hl t hi).2.2.2.1 (hl t hi).2.2.2.2).2
  refine measurable_of_isOpen fun W hW => ?_
  have hpieces (n : ℕ) : MeasurableSet (g ⁻¹' W ∩ B n) := by
    obtain ⟨V,hV,heq⟩ := continuousOn_iff'.mp (hcont n) W hW
    rw [heq]
    exact hV.measurableSet.inter (hB n).2.2.1
  have hm := MeasurableSet.iUnion hpieces
  rw [← inter_iUnion,he] at hm
  have heq : I.domRestrict g ⁻¹' W = (Subtype.val : I → ℝ) ⁻¹' (g ⁻¹' W ∩ I) := by
    ext x
    exact ⟨fun h => ⟨h,x.property⟩,fun h => h.1⟩
  change MeasurableSet (I.domRestrict g ⁻¹' W)
  rw [heq]
  exact hm.preimage measurable_subtype_coe

end RemovableSingularityLean.IntrinsicFlux
