/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLift
import RemovableSingularityLean.IntrinsicFlux.FluxJumpFactor
import Mathlib.Tactic.Ring

/-!
# Polar coordinates at a terminal tie

§5. At a last minimizing point, the polar
inverse gives the common tangential derivative of the shifted radius.
Pairing the selected direction with any other arrival having this
derivative gives the angular Jacobian on the selected side.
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

theorem flux_angle_speed {S : Set E3} {X : Q → E3} {G : E3 → Q} {q : Q}
    {s : E3 → ℝ} {γ : ℝ → E3} {t l : ℝ} {v : E3}
    (hX : DifferentiableAt ℝ X q) (hG : DifferentiableAt ℝ G (X q))
    (h0 : G (X q) = q) (hi : ∀ᶠ y in 𝓝[S] (X q), X (G y) = y)
    (hmin : ∀ᶠ y in 𝓝[S] (X q), s y ≤ l + (G y).1) (he : s (X q) = l + q.1)
    (ht : γ t = X q) (hg : DifferentiableAt ℝ γ t) (hs : DifferentiableAt ℝ (s ∘ γ) t)
    (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S)
    (hv : MassTangent S (X q) v) (hn : ‖v‖ = 1) (hd : ⟪v,deriv γ t⟫ = deriv (s ∘ γ) t) :
    let L := fderiv ℝ X q
    (∀ w, ⟪L (1,0),L w⟫ = w.1) → L (1,0) ≠ v →
    |deriv (fun r => (G (γ r)).2) t| * ‖L (0,1)‖ =
      ‖L (1,0) - v‖ / 2 * ‖deriv γ t‖ := by
  intro L hrad hne
  obtain ⟨hl,ha,hr⟩ := flux_lift_deriv hX hG h0 hi hmin he ht hg hs hm
  rw [ha.deriv]
  exact flux_jump_factor (L := L) (hrad (1,0)) (hrad (0,1)) hn hne
    (flux_lift_tangent hX hG h0 hi hv) hl (hd.trans hr.symm)

theorem flux_angle_chart {S P U : Set E3} {p a b : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    {q : Q} {G : E3 → Q}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hpp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (ht : q.1 ∈ Ioo 0 (2*d)) (hg : G (A q).1 = q) (hG : ContDiffAt ℝ 1 G (A q).1)
    (hi : ∀ᶠ y in 𝓝[S] (A q).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y)
    (he : fluxRadius S P d k (A q).1 = k * R S d p / 20 + q.1) :
    let X := fun z => (A z).1
    let s := fluxRadius S P d k
    let e := (A q).2
    MassTangent S (X q) e ∧ ‖e‖ = 1 ∧
    ∀ {γ : ℝ → E3} {t : ℝ}, γ t = X q → DifferentiableAt ℝ γ t →
      DifferentiableAt ℝ (s ∘ γ) t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
      ⟪e,deriv γ t⟫ = deriv (s ∘ γ) t ∧
      ∀ v, MassTangent S (X q) v → ‖v‖ = 1 → ⟪v,deriv γ t⟫ = deriv (s ∘ γ) t → e ≠ v →
        |deriv (fun r => (G (γ r)).2) t| * ‖fderiv ℝ X q (0,1)‖ =
          ‖e - v‖ / 2 * ‖deriv γ t‖ := by
  intro X s e
  have ht' : q.1 ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  have hpos := hA.position ht' q.2
  have htan : MassTangent S (X q) e := ⟨_,_,rfl,hpos.2.2.2.1,hpos.2.2.1⟩
  have hn : ‖e‖ = 1 := (hA _ ht' q.2).1.2.1
  refine ⟨htan,hn,?_⟩
  intro γ t hγ hg' hsg hm
  let L := fderiv ℝ X q
  have hv : L (1,0) = e := hpos.2.2.2.2.2
  obtain ⟨j,m,hj⟩ := hA.jacobi hδ (mul_pos zero_lt_two hd) hs hp ho h0 ha hb hab
  obtain ⟨_,_,h₁,h₂,_⟩ := (hj q.2).2.2.2 q.1 (Ioo_subset_Ico_self ht)
  have hrad (w : Q) : ⟪L (1,0),L w⟫ = w.1 := by
    have hw : L w = w.1 • L (1,0) + w.2 • L (0,1) := by
      rw [← map_smul,← map_smul,← map_add]
      simp
    have h₁' : ⟪L (1,0),L (1,0)⟫ = 1 := h₁
    have h₂' : ⟪L (1,0),L (0,1)⟫ = 0 := h₂
    rw [hw,inner_add_right,real_inner_smul_right,real_inner_smul_right,h₁',h₂']
    ring
  have hX : DifferentiableAt ℝ X q := hpos.1.differentiableAt one_ne_zero
  have hgd := hG.differentiableAt one_ne_zero
  have hmin := flux_time_support hs hPS hpp hd hk hδ hA (fun θ => congrArg Prod.fst (h0 θ)) hi
  have hright : ∀ᶠ y in 𝓝[S] (X q), X (G y) = y := hi.mono fun _ h => h.2
  obtain ⟨hl,_,hr⟩ := flux_lift_deriv hX hgd hg hright hmin he hγ hg' hsg hm
  constructor
  · rw [← hv,← hl]
    exact (hrad _).trans hr
  intro v hv' hvn hdv hne
  rw [← hv] at hne ⊢
  exact flux_angle_speed hX hgd hg hright hmin he hγ hg' hsg hm hv' hvn hdv hrad hne

end RemovableSingularityLean.IntrinsicFlux
