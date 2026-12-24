/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenAngles
import RemovableSingularityLean.IntrinsicFlux.FluxLevelSide
import Mathlib.Tactic.Linarith

/-!
# Endpoints of oriented level intervals

§5. At any transverse interior cut, the sign of the
oriented stopping derivative distinguishes the two kinds of endpoint.
The remaining endpoints are the two representatives of the seam.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_open_boundary {T : ℝ → ℝ} {ε l r b c : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hc : ContinuousOn (fluxClosedStop T) (Icc (-π) π))
    (hbc : b < c) (hb : -π ≤ b) (hc' : c ≤ π)
    (hi : Ioo b c ⊆ fluxOpenAngles ε l T r) :
    let τ := fluxClosedStop T
    2*l < r ∧ ∀ u ∈ Icc b c, ε*u ∈ Icc (-π) π ∧ r ≤ l + τ (ε*u) ∧
      (u ∉ fluxOpenAngles ε l T r → u ∈ Ioo (-π) π → l + τ (ε*u) = r) := by
  intro τ
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hbc
  have hl := (hi hv).2.1
  refine ⟨hl,?_⟩
  have hm : MapsTo (fun u => ε*u) (Icc b c) (Icc (-π) π) := by
    intro u hu
    have hu' := Icc_subset_Icc hb hc' hu
    rcases hε with rfl|rfl
    · simpa using hu'
    change -1 * u ∈ Icc (-π) π
    rw [neg_one_mul]
    exact ⟨neg_le_neg hu'.2,neg_le.mp hu'.1⟩
  have hj : ContinuousOn (fun u => l + τ (ε*u)) (Icc b c) :=
    continuousOn_const.add (hc.comp (continuousOn_const.mul continuousOn_id) hm)
  intro u hu
  have : NeBot (𝓝[Ioo b c] u) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hbc.ne]; exact hu)
  have he : r ≤ l + τ (ε*u) := ge_of_tendsto
    ((hj u hu).mono Ioo_subset_Icc_self) (eventually_mem_nhdsWithin.mono fun _ hx =>
      (hi hx).2.2.le)
  exact ⟨hm hu,he,fun hn hu' => he.eq_or_lt.elim Eq.symm fun h => (hn ⟨hu',hl,h⟩).elim⟩

theorem flux_open_sign {T : ℝ → ℝ} {ε l r b c : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hbc : b < c) (hi : Ioo b c ⊆ fluxOpenAngles ε l T r) :
    let τ := fluxClosedStop T
    (l + τ (ε*b) = r → ContDiffAt ℝ 1 τ (ε*b) → deriv τ (ε*b) ≠ 0 →
      0 < ε * deriv τ (ε*b)) ∧
    (l + τ (ε*c) = r → ContDiffAt ℝ 1 τ (ε*c) → deriv τ (ε*c) ≠ 0 →
      ε * deriv τ (ε*c) < 0) := by
  intro τ
  constructor
  · intro hr hd hne
    obtain ⟨u,hu,hs⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.mpr hbc))
      (nhdsWithin_le_nhds (flux_level_side hd hne hε hr))).exists
    have h := (hi (show b + u ∈ Ioo b c by constructor <;> linarith [hu.1,hu.2])).2.2
    rw [mul_add] at h
    exact pos_of_mul_pos_left (hs.1.mp h) hu.1.le
  intro hr hd hne
  obtain ⟨u,hu,hs⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (sub_neg.mpr hbc))
    (nhdsWithin_le_nhds (flux_level_side hd hne hε hr))).exists
  have h := (hi (show c + u ∈ Ioo b c by constructor <;> linarith [hu.1,hu.2])).2.2
  rw [mul_add] at h
  exact neg_of_mul_pos_left (hs.1.mp h) hu.2.le

end RemovableSingularityLean.IntrinsicFlux
