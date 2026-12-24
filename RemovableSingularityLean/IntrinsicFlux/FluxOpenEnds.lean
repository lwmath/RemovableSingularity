/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenBoundary
import RemovableSingularityLean.IntrinsicFlux.FluxLevelSide
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Realizing transverse crossings and seam points as arc endpoints

§5. At a transverse tie the sign of the stopping
derivative gives an entire one-sided interval of admissible angles.
The endpoint of the arc covering that side must be the crossing.
At an uncut seam both representatives occur as endpoints.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology
open scoped Real ContDiff

variable {b c : ℕ → ℝ} {T : ℝ → ℝ} {ε l r : ℝ}

private theorem flux_open_end_of_side {I : Set ℝ} (hi : I = ⋃ n, Ioo (b n) (c n))
    (hend : ∀ n, b n < c n → -π ≤ b n ∧ c n ≤ π ∧ b n ∉ I ∧ c n ∉ I)
    {x : ℝ} (hx : x ∉ I) :
    (I ∈ 𝓝[>] x → ∃ n, b n < c n ∧ b n = x) ∧
    (I ∈ 𝓝[<] x → ∃ n, b n < c n ∧ c n = x) := by
  have hpiece (n) : Ioo (b n) (c n) ⊆ I := hi ▸ subset_iUnion (fun m => Ioo (b m) (c m)) n
  have hcover {u} (hu : u ∈ I) : ∃ n, u ∈ Ioo (b n) (c n) := mem_iUnion.mp (hi ▸ hu)
  constructor
  · intro h
    obtain ⟨z,hz,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    obtain ⟨u,hu⟩ := nonempty_Ioo.mpr (show x < z from hz)
    obtain ⟨n,hn⟩ := hcover (hsub hu)
    have hbc := hn.1.trans hn.2
    refine ⟨n,hbc,le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)⟩
    · exact (hend n hbc).2.2.1 (hsub ⟨hlt,hn.1.trans hu.2⟩)
    exact hx (hpiece n ⟨hlt,hu.1.trans hn.2⟩)
  intro h
  obtain ⟨z,hz,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  obtain ⟨u,hu⟩ := nonempty_Ioo.mpr (show z < x from hz)
  obtain ⟨n,hn⟩ := hcover (hsub hu)
  have hbc := hn.1.trans hn.2
  refine ⟨n,hbc,le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)⟩
  · exact hx (hpiece n ⟨hn.1.trans hu.2,hlt⟩)
  exact (hend n hbc).2.2.2 (hsub ⟨hu.1.trans hn.2,hlt⟩)

theorem flux_open_ends (hε : ε = 1 ∨ ε = -1) (hl : 2*l < r)
    (hi : fluxOpenAngles ε l T r = ⋃ n, Ioo (b n) (c n))
    (hend : ∀ n, b n < c n → -π ≤ b n ∧ c n ≤ π ∧
      b n ∉ fluxOpenAngles ε l T r ∧ c n ∉ fluxOpenAngles ε l T r)
    {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) (hr : l + fluxClosedStop T θ = r)
    (hd : ContDiffAt ℝ 1 (fluxClosedStop T) θ) (hne : deriv (fluxClosedStop T) θ ≠ 0) :
    (0 < ε * deriv (fluxClosedStop T) θ → ∃ n, b n < c n ∧ b n = ε*θ) ∧
    (ε * deriv (fluxClosedStop T) θ < 0 → ∃ n, b n < c n ∧ c n = ε*θ) := by
  let x := ε*θ
  let τ := fluxClosedStop T
  have he : ε*x = θ := by
    unfold x
    rcases hε with rfl | rfl <;> simp
  have hx : x ∈ Ioo (-π) π := by
    unfold x
    rcases hε with h | h
    · rwa [h,one_mul]
    rw [h,neg_one_mul]
    exact ⟨neg_lt_neg hθ.2,neg_lt.mp hθ.1⟩
  have hnot : x ∉ fluxOpenAngles ε l T r := by
    intro h
    have hh := h.2.2
    rw [he,hr] at hh
    exact lt_irrefl _ hh
  have ht : Tendsto (fun u : ℝ => u-x) (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt (fun u : ℝ => u-x) x := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using h.tendsto
  have hs : ∀ᶠ u in 𝓝 x, 0 < (ε * deriv τ θ) * (u-x) → u ∈ fluxOpenAngles ε l T r := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,ht.eventually (flux_level_side hd hne hε hr)]
      with u hu h
    intro hp
    refine ⟨hu,hl,?_⟩
    have hu' := h.1.mpr hp
    rwa [mul_sub,he,add_sub_cancel] at hu'
  obtain ⟨hleft,hright⟩ := flux_open_end_of_side hi hend hnot
  constructor
  · intro hp
    apply hleft
    filter_upwards [nhdsWithin_le_nhds hs,self_mem_nhdsWithin] with u hu h
    exact hu (mul_pos hp (sub_pos.mpr h))
  intro hp
  apply hright
  filter_upwards [nhdsWithin_le_nhds hs,self_mem_nhdsWithin] with u hu h
  exact hu (mul_pos_of_neg_of_neg hp (sub_neg.mpr h))

theorem flux_open_seam_ends (hε : ε = 1 ∨ ε = -1) (hl : 2*l < r)
    (hi : fluxOpenAngles ε l T r = ⋃ n, Ioo (b n) (c n))
    (hend : ∀ n, b n < c n → -π ≤ b n ∧ c n ≤ π ∧
      b n ∉ fluxOpenAngles ε l T r ∧ c n ∉ fluxOpenAngles ε l T r)
    (hc : ContinuousOn (fluxClosedStop T) (Icc (-π) π))
    (he : fluxClosedStop T (-π) = fluxClosedStop T π) (hr : r < l + fluxClosedStop T π) :
    (∃ n, b n < c n ∧ b n = -π) ∧ (∃ n, b n < c n ∧ c n = π) := by
  let I := fluxOpenAngles ε l T r
  let τ := fluxClosedStop T
  have hπ := (neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos
  have hm : MapsTo (fun u => ε*u) (Icc (-π) π) (Icc (-π) π) := by
    intro u hu
    rcases hε with h | h
    · simpa only [h,one_mul] using hu
    change ε*u ∈ Icc (-π) π
    rw [h,neg_one_mul]
    exact ⟨neg_le_neg hu.2,neg_le.mp hu.1⟩
  have hj : ContinuousOn (fun u => l + τ (ε*u)) (Icc (-π) π) :=
    continuousOn_const.add (hc.comp (continuousOn_const.mul continuousOn_id) hm)
  have hs {u} (hu : u ∈ Icc (-π) π) (hp : r < l + τ (ε*u)) : I ∈ 𝓝[Ioo (-π) π] u := by
    have h := (hj u hu).mono Ioo_subset_Icc_self
    filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds hp)] with v hv hv'
    exact ⟨hv,hl,hv'⟩
  have h₁ : r < l + τ (ε * (-π)) := by
    rcases hε with h | h <;> simpa [τ,h,he] using hr
  have h₂ : r < l + τ (ε * π) := by
    rcases hε with h | h <;> simpa [τ,h,he] using hr
  have ha : -π ∉ I := fun h => lt_irrefl _ h.1.1
  have hb : π ∉ I := fun h => lt_irrefl _ h.1.2
  exact ⟨(flux_open_end_of_side hi hend ha).1
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hπ) (hs (left_mem_Icc.mpr hπ.le) h₁)),
    (flux_open_end_of_side hi hend hb).2
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hπ) (hs (right_mem_Icc.mpr hπ.le) h₂))⟩

end RemovableSingularityLean.IntrinsicFlux
