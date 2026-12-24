/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelCoordinates
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import Mathlib.Tactic.Linarith

/-!
# Open angular arcs oriented by the normal

§5. Cutting at the seam in each fan costs one point
on each level. The open angular domain varies in an open subset
of the level-angle plane, before the change to arclength.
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

/-- Strict angles in increasing orientation, with both seam representatives removed. -/
@[expose] def fluxOpenAngles (ε l : ℝ) (T : ℝ → ℝ) (r : ℝ) : Set ℝ :=
  {u ∈ Ioo (-π) π | 2*l < r ∧ r < l + fluxClosedStop T (ε*u)}

theorem flux_open_angles {T : ℝ → ℝ} {ε : ℝ} (l : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hc : ContinuousOn (fluxClosedStop T) (Icc (-π) π))
    (ht : EqOn (fluxClosedStop T) T (Ioc (-π) π)) :
    let I := fluxOpenAngles ε l T
    IsOpen {z : Q | z.2 ∈ I z.1} ∧
    ∀ a : ℝ → ℝ ≃o ℝ, ∀ r,
      a r '' I r ⊆ fluxLevelDomain a ε l T r ∧
      fluxLevelDomain a ε l T r ⊆ insert (a r (ε*π)) (a r '' I r) := by
  intro I
  have he (u) : ε * (ε * u) = (u : ℝ) := by rcases hε with rfl|rfl <;> simp
  have hi {u} (hu : u ∈ Ioo (-π) π) : ε*u ∈ Ioo (-π) π := by
    rcases hε with rfl|rfl
    · simpa using hu
    rw [neg_one_mul]
    exact ⟨neg_lt_neg hu.2,neg_lt.mp hu.1⟩
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hl,hr⟩
    have hh := (hc _ (Ioo_subset_Icc_self (hi hz))).continuousAt
      (Icc_mem_nhds (hi hz).1 (hi hz).2)
    have h : ContinuousAt (fun z : Q => l + fluxClosedStop T (ε*z.2)) z :=
      continuousAt_const.add (hh.comp (f := fun z : Q => ε*z.2) (continuousAt_const.mul continuousAt_snd))
    filter_upwards [continuousAt_snd (Ioo_mem_nhds hz.1 hz.2),
      continuousAt_fst.eventually (lt_mem_nhds hl),
      continuousAt_fst.eventually_lt h hr] with y hy h₁ h₂
    exact ⟨hy,h₁,h₂⟩
  intro a r
  constructor
  · rintro _ ⟨u,⟨hu,hl,hr⟩,rfl⟩
    have hθ := Ioo_subset_Ioc_self (hi hu)
    rw [ht hθ] at hr
    exact ⟨ε*u,⟨hθ,hl,hr⟩,by simp [he]⟩
  rintro _ ⟨θ,⟨hθ,hl,hr⟩,rfl⟩
  rcases hθ.2.eq_or_lt with h|h
  · exact Or.inl (congrArg (fun t => a r (ε*t)) h)
  refine Or.inr ⟨ε*θ,⟨hi ⟨hθ.1,h⟩,hl,?_⟩,rfl⟩
  rw [he,ht hθ]
  exact hr

end RemovableSingularityLean.IntrinsicFlux
