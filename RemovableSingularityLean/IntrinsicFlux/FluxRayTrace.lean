/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayIdentity
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnFubini
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endpoint bounds for the radial flux

§5. The last minimizing time gives the
terminal angular density for the weight f²/s. At the core circle the
same polar density is the speed of the angular parametrization.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_ray_trace {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {a : Q → ℝ} {f : E3 → ℝ} {m L : ℝ} :
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let γ := fun θ => (A p (l,θ)).1
    ∀ θ ∈ Ioc (-π) π, m ≤ a (τ θ,θ) → a (l,θ) ≤ L →
      m * (f (A p (T p θ,θ)).1 ^ 2 / s (A p (T p θ,θ)).1 *
        fluxPolarDensity (A p) (T p θ,θ)) ≤ fluxRayEnd (A p) a f l (τ θ,θ) ∧
      fluxRayEnd (A p) a f l (l,θ) ≤ L * (f (γ θ) ^ 2 * (‖deriv γ θ‖ / s (γ θ))) := by
  intro l τ s γ θ hθ hm hL
  have he : τ θ = T p θ := (flux_turn_lipschitz hs hproper ho hd hk hsel hp).2.2.1 hθ
  rw [he] at hm ⊢
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨u,v,δ,hδ,_,_,_,hA,_⟩,_,_,_,hstop⟩ := hfan p hp
  obtain ⟨ht,hmin,_⟩ := hstop θ hθ
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hlt : l ≤ T p θ := (le_mul_of_one_le_left hl.le one_le_two).trans ht.1
  have htd := hlt.trans_lt ht.2
  have hx : s (A p (T p θ,θ)).1 = l + T p θ :=
    (hmin _ ⟨hl.le.trans hlt,ht.2⟩).mpr le_rfl
  have hy : s (γ θ) = l + l := (hmin l ⟨hl.le,htd⟩).mpr hlt
  have hγ : ‖deriv γ θ‖ = fluxPolarDensity (A p) (l,θ) := by
    have hc := (hA l ⟨(neg_lt_zero.mpr hδ).trans hl,htd⟩ θ).2.fst
    have hline : HasDerivAt (fun t : ℝ => (l,t)) (0,1) θ :=
      (hasDerivAt_const θ l).prodMk (hasDerivAt_id' θ)
    exact congrArg norm ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      θ (f := fun t : ℝ => (l,t)) hline).deriv
  have hj (q) : 0 ≤ fluxPolarDensity (A p) q := norm_nonneg _
  constructor
  · rw [hx,fluxRayEnd]
    refine (mul_le_mul_of_nonneg_right hm (mul_nonneg (div_nonneg (sq_nonneg _)
      (add_nonneg hl.le (hl.le.trans hlt))) (hj _))).trans_eq ?_
    dsimp only
    ring
  rw [hy,hγ,fluxRayEnd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg _)
    (div_nonneg (hj _) (add_nonneg hl.le hl.le))))
  dsimp only [γ]
  exact le_of_eq (by ring)

end RemovableSingularityLean.IntrinsicFlux
