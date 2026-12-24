/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionDisks
import RemovableSingularityLean.FiniteGenus.DirectionUnique
import RemovableSingularityLean.FiniteGenus.DirectionRestrict
import Mathlib.Tactic.NormNum

/-!
# Agreement of the comparison disks across frames

§3. Restrict both disks to the same horizontal frame. The trace
on the geometric rim determines the solution, independently of the two
parametrizations. Include the endpoint heights by continuity.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

theorem direction_agree {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) :
    ∃ δ > 0, ∀ h : ℝ, |h| ≤ δ → ∀ n : E3, ‖n‖ = 1 →
      ∀ v w : ℝ → E3 → ℝ, comparisonDisks (fun x => F (h • x)) n v δ →
        comparisonDisks (fun x => F (h • x)) n w δ →
        (∀ s ∈ J, ∀ y : E3, ⟪n,y⟫ = 0 → ‖y‖ = 1 → v s y = w s y) →
        ∀ s ∈ I, ∀ y : E3, ⟪n,y⟫ = 0 → ‖y‖ ≤ 1 → v s y = w s y := by
  obtain ⟨δ, hδ, hδ', hu⟩ := direction_unique hl hh hF hell
  refine ⟨δ, hδ, ?_⟩
  intro h hs n hn v w hv hw hb s ht y hy hy'
  obtain ⟨i, hi⟩ := direction_frame hn
  have ho (z) : ⟪n, i z⟫ = 0 := (hi _).mpr ⟨z, rfl⟩
  have he : EqOn (fun t => v t y) (fun t => w t y) J := by
    intro t hJ
    have hu' := hu n i h hn ho hs _ _
      (direction_restrict hh hF (hs.trans hδ') hn hi hv hJ)
      (direction_restrict hh hF (hs.trans hδ') hn hi hw hJ)
      (fun z hz => hb t hJ _ (ho z) ((i.norm_map z).trans hz))
    obtain ⟨z, rfl⟩ := (hi _).mp hy
    exact hu' (mem_closedBall_zero_iff.mpr ((i.norm_map z).symm.trans_le hy'))
  have hc (u : ℝ → E3 → ℝ) (hd : comparisonDisks (fun x => F (h • x)) n u δ) :
      ContinuousOn (fun t => u t y) I :=
    hd.1.comp (f := fun t => (t, y)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, hy, hy'⟩)
  exact he.of_subset_closure (hc v hv) (hc w hw) Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) ht

end RemovableSingularityLean.FiniteGenus
