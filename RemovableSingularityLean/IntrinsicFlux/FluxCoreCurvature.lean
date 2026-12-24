/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Tactic.Linarith

/-!
# Curvature on the inner boundary of a selected cell

§5. The core circle lies in the curvature control region
of its center. The shifted radius there is twice the core radius.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_core_curvature {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let γ := fun θ => (A p (l,θ)).1
    let s := fluxRadius S P d k
    ∀ θ ∈ Ioc (-π) π, 0 < s (γ θ) ∧ s (γ θ) * gapBaseCurvature S (γ θ) ≤ k / 5 := by
  intro l γ s θ hθ
  obtain ⟨_,hPK,_,_,hbound,_,_,_,_,_,_,_,_,_,_,_,_,hcircle,_⟩ := hsel
  have hr := cappedRadius_pos hs hd (hPK hp.1).1
  have hkr := mul_pos hk hr
  have hl : 0 < l := div_pos hkr (by norm_num)
  have hx : γ θ ∈ S ∧ intrinsicEDist S p (γ θ) = ENNReal.ofReal l :=
    (hcircle p hp).1.mapsTo hθ
  have he : s (γ θ) = l + l := ((hcircle p hp).2 θ hθ).2.2
  have hle : l ≤ 4 * (k * cappedRadius S d p) := by
    unfold l
    linarith only [hkr]
  have hcurv := (hbound p hp.1 (γ θ) hx.1 (hx.2.trans_le (ENNReal.ofReal_le_ofReal hle))).2
  rw [he]
  refine ⟨add_pos hl hl,?_⟩
  unfold l
  linarith only [mul_le_mul_of_nonneg_left hcurv hk.le,hkr]

end RemovableSingularityLean.IntrinsicFlux
