/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelEnd
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Joining two level arcs through a corner

§5. The left and right limits of the position agree,
although the two oriented unit tangents may differ. Off the corner
the glued curve has the tangent given by the unique incoming ray.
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

/-- A local continuation through one corner, with one-sided velocities. -/
@[expose] def FluxLevelJoin (S : Set E3) (ν : E3 → E3) (s : E3 → ℝ)
    (r : ℝ) (x b c : E3) (γ : ℝ → E3) : Prop :=
  γ 0 = x ∧ Continuous γ ∧
  HasDerivWithinAt γ (tubeCross (ν x) b) (Iic 0) 0 ∧
  HasDerivWithinAt γ (tubeCross (ν x) c) (Ici 0) 0 ∧
  ‖tubeCross (ν x) b‖ = 1 ∧ ‖tubeCross (ν x) c‖ = 1 ∧
  ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ S ∧ s (γ u) = r ∧
    (u ≠ 0 → γ u ∉ fluxInterface S s ∧
      let v := tubeCross (ν (γ u)) (fluxDirection S s (γ u))
      HasDerivAt γ v u ∧ ‖v‖ = 1)

theorem flux_level_join {S : Set E3} {ν : E3 → E3} {s : E3 → ℝ} {r m n : ℝ}
    {x b c : E3} {g h : ℝ → E3 × E3} (hm : m < 0) (hn : 0 < n)
    (hg : FluxLevelEnd S ν s r m x b g) (hh : FluxLevelEnd S ν s r n x c h) :
    FluxLevelJoin S ν s r x b c (fun u => if u ≤ 0 then (g u).1 else (h u).1) := by
  let γ := fun u => if u ≤ 0 then (g u).1 else (h u).1
  obtain ⟨hg0,hgc,hg',hg⟩ := hg
  obtain ⟨hh0,hhc,hh',hh⟩ := hh
  have he : (g 0).1 = (h 0).1 := by rw [hg0,hh0]
  have hl (u : ℝ) (hu : u ≤ 0) : γ u = (g u).1 := ite_eq_left hu
  have hr (u : ℝ) (hu : 0 ≤ u) : γ u = (h u).1 := by
    rcases hu.eq_or_lt with h|h
    · subst u
      exact (hl _ le_rfl).trans he
    exact ite_eq_right h.not_ge
  have hg1 := (hg' 0).2
  have hh1 := (hh' 0).2
  rw [hg0] at hg1
  rw [hh0] at hh1
  refine ⟨(hl _ le_rfl).trans (congrArg Prod.fst hg0),?_,
    hg1.1.hasDerivWithinAt.congr_of_mem hl le_rfl,
    hh1.1.hasDerivWithinAt.congr_of_mem hr le_rfl,hg1.2,hh1.2,?_⟩
  · exact hgc.fst.if_le hhc.fst continuous_id continuous_const (fun _ h => by
      change _ = (0 : ℝ) at h
      subst_vars
      exact he)
  change ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ S ∧ s (γ u) = r ∧
    (u ≠ 0 → γ u ∉ fluxInterface S s ∧
      let v := tubeCross (ν (γ u)) (fluxDirection S s (γ u))
      HasDerivAt γ v u ∧ ‖v‖ = 1)
  filter_upwards [hg,hh] with u hu hv
  rcases le_or_gt u 0 with h|h
  · rw [hl _ h]
    refine ⟨(hg' u).1,hu.1.mpr (mul_nonneg_of_nonpos_of_nonpos hm.le h),?_⟩
    intro hne
    have hu' := h.lt_of_ne hne
    obtain ⟨h₁,h₂⟩ := hu.2 (mul_pos_of_neg_of_neg hm hu')
    refine ⟨h₁,?_⟩
    rw [flux_direction_eq h₂]
    exact ⟨(hg' u).2.1.congr_of_eventuallyEq
      ((gt_mem_nhds hu').mono fun t ht => hl t (le_of_lt ht)),(hg' u).2.2⟩
  rw [hr _ h.le]
  obtain ⟨h₁,h₂⟩ := hv.2 (mul_pos hn h)
  refine ⟨(hh' u).1,hv.1.mpr (mul_pos hn h).le,fun _ => ⟨h₁,?_⟩⟩
  rw [flux_direction_eq h₂]
  exact ⟨(hh' u).2.1.congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun t ht => hr t (le_of_lt ht)),(hh' u).2.2⟩

end RemovableSingularityLean.IntrinsicFlux
