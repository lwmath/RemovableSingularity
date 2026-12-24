/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxLevelSide
import Mathlib.Tactic.NormNum

/-!
# A level branch near a transverse crossing

§5. At fixed radius the sign of the oriented
stopping-time derivative selects the part of the level in the cell.
On the strict side the ray is still minimizing before its first tie,
so its velocity is the unique incoming direction.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_level_branch {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {θ r ε : ℝ} (hθ : θ ∈ Ioo (-π) π) (hε : ε = 1 ∨ ε = -1) :
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let z := fun u => A p (r-l,θ+ε*u)
    2*l < r → l + τ θ = r → ContDiffAt ℝ 1 τ θ → deriv τ θ ≠ 0 →
    ∀ᶠ u in 𝓝 (0 : ℝ), (s (z u).1 = r ↔ 0 ≤ (ε * deriv τ θ) * u) ∧
      (0 < (ε * deriv τ θ) * u →
        (z u).1 ∉ fluxInterface S s ∧ fluxIncoming S s (z u).1 = {(z u).2}) := by
  intro l τ s z hcore hr hτ hdτ
  have he : EqOn τ (T p) (Ioc (-π) π) :=
    (flux_turn_lipschitz hs hproper ho hd hk hsel hp).2.2.1
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨_,_,_,_,hstop⟩ := hfan p hp
  have hl : 0 < l :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have ht : r-l ∈ Ioo 0 (2*d) := by
    refine ⟨sub_pos.mpr ((lt_add_of_pos_right l hl).trans (by rwa [← two_mul])),?_⟩
    rw [← hr,add_sub_cancel_left,he (Ioo_subset_Ioc_self hθ)]
    exact (hstop θ (Ioo_subset_Ioc_self hθ)).1.2
  have hc : ContinuousAt (fun u : ℝ => θ + ε*u) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hm : ∀ᶠ u in 𝓝 (0 : ℝ), θ + ε*u ∈ Ioo (-π) π :=
    hc.eventually (isOpen_Ioo.eventually_mem (by simpa only [mul_zero,add_zero] using hθ))
  filter_upwards [hm,flux_level_side hτ hdτ hε hr] with u hu hside
  have hφ := Ioo_subset_Ioc_self hu
  obtain ⟨_,hv,_,hint,_⟩ := hstop _ hφ
  obtain ⟨hgt,hlt⟩ := hside
  rw [he hφ] at hgt hlt
  have hval : s (z u).1 = r ↔ r-l ≤ T p (θ+ε*u) := by
    have h : s (z u).1 = l + (r-l) ↔ r-l ≤ T p (θ+ε*u) :=
      hv (r-l) (Ioo_subset_Ico_self ht)
    rw [show l + (r-l) = r by rw [add_comm,sub_add_cancel]] at h
    exact h
  refine ⟨hval.trans ?_,?_⟩
  · rw [sub_le_iff_le_add,add_comm]
    simpa only [not_lt] using not_congr hlt
  intro hpos
  apply hint (r-l)
  exact ⟨ht.1,sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact hgt.mpr hpos)⟩

end RemovableSingularityLean.IntrinsicFlux
