/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAgree
public import RemovableSingularityLean.FiniteGenus.DirectionLeaf
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# A single family of unshifted direction disks

§3. The family uses the normalized direction off
the sphere. It agrees with any small comparison solution with the same
boundary values. Vertical invariance and stationarity are unconditional
on joint regularity in the direction.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

local notation "O" => ball (0 : E3) (1 / 4)
local notation "P" => (E3 × E3) × ℝ

/-- Agreement on every local choice of small comparison disks, including
the two endpoint heights, gives a frame-independent family. -/
@[expose] def directionFamily (F : E3 → E3 → ℝ) (δ : ℝ) (V : P → ℝ) : Prop :=
  (∀ n : E3, ‖n‖ = 1 → ∃ v : ℝ → E3 → ℝ, comparisonDisks F n v δ ∧
    (∀ s ∈ I, ∀ y : E3, ⟪n,y⟫ = 0 → ‖y‖ = 1 → v s y = s) ∧
    ∀ x t, V ((x,n),t) = v t (diskBase n x)) ∧
  (∀ d : E3, d ≠ 0 → ∀ v : ℝ → E3 → ℝ, comparisonDisks F (normalize d) v δ →
    (∀ s ∈ J, ∀ y : E3, ⟪normalize d,y⟫ = 0 → ‖y‖ = 1 → v s y = s) →
    ∀ t ∈ I, ∀ x ∈ O, V ((x,d),t) = v t (diskBase (normalize d) x))

theorem directionFamily.equation {F : E3 → E3 → ℝ} {δ : ℝ} {V : P → ℝ}
    (hv : directionFamily F δ V) (n : E3) (hn : ‖n‖ = 1) (s : ℝ) (hs : s ∈ J) :
    (∀ y : E3, ∀ c : ℝ, V ((y + c • n,n),s) = V ((y,n),s)) ∧
    ∀ x ∈ O, ContDiffAt ℝ 2 (fun z => V ((z,n),s)) x ∧
      graphEquationAt F (diskLeaf V n s) n (leafPoint (diskLeaf V n s) n x) := by
  obtain ⟨v, h, _, he⟩ := hv.1 n hn
  exact direction_leaf hn h he s hs

theorem direction_family (hdir : diskDirichletL4) (hext : diskExtension)
    (hsch : diskSchauder) {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) :
    ∃ δ > 0, ∃ ρ > 0, ∀ h : ℝ, |h| < ρ →
      ∃ V : P → ℝ, directionFamily (fun x => F (h • x)) δ V := by
  obtain ⟨δ, hδ, huniq⟩ := direction_agree hl hh hF hell
  obtain ⟨ρ, hr, hsol⟩ := direction_disks hdir hext hsch hl hh hF hell hδ
  refine ⟨δ, hδ, min ρ δ, lt_min hr hδ, ?_⟩
  intro h hs
  obtain ⟨hs₀, hs₁⟩ := lt_min_iff.mp hs
  choose! v hv hb using hsol h hs₀
  let V := fun q : P => v (normalize q.1.2) q.2 (diskBase (normalize q.1.2) q.1.1)
  refine ⟨V, ?_, ?_⟩
  · intro n hn
    refine ⟨v n, hv n hn, hb n hn, ?_⟩
    intro x t
    simp only [V, normalize_eq_self_of_norm_eq_one hn]
  · intro d hd w hw hw' t ht x hx
    have hn := norm_normalize hd
    refine huniq h hs₁.le _ hn _ _ (hv _ hn) hw ?_ t ht _ (diskBase_orthogonal hn x) ?_
    · intro s hs y hy hy'
      exact (hb _ hn s (Ioo_subset_Icc_self hs) y hy hy').trans (hw' s hs y hy hy').symm
    · have hinner := abs_real_inner_le_norm (normalize d) x
      rw [hn, one_mul] at hinner
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
      linarith only [hinner, mem_ball_zero_iff.mp hx]

end RemovableSingularityLean.FiniteGenus
