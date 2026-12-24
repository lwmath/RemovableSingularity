/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonFromCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# The constant boundary disks in every direction

Use the zero angular datum for every unit normal. The choice of an
orthonormal frame here need not depend continuously on the normal.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set RemovalCriteria Submodule
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "I" => Icc (-1 : ℝ) 1

theorem direction_frame {n : E3} (hn : ‖n‖ = 1) :
    ∃ i : Plane →ₗᵢ[ℝ] E3, ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w := by
  let K := (ℝ ∙ n)ᗮ
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let e : K ≃ₗᵢ[ℝ] Plane := (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn').repr
  refine ⟨K.subtypeₗᵢ.comp e.symm.toLinearIsometry, ?_⟩
  intro w
  constructor
  · intro hw
    let a : K := ⟨w, mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
    exact ⟨e a, congrArg Subtype.val (e.symm_apply_apply a)⟩
  · rintro ⟨z, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_right.mp (e.symm z).property

theorem direction_disks (hdir : diskDirichletL4) (hext : diskExtension)
    (hsch : diskSchauder) {F : E3 → E3 → ℝ} {l d : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) (hd : 0 < d) :
    ∃ ρ > 0, ∀ h : ℝ, |h| < ρ → ∀ n : E3, ‖n‖ = 1 →
      ∃ v : ℝ → E3 → ℝ, comparisonDisks (fun x => F (h • x)) n v d ∧
        ∀ s ∈ I, ∀ y : E3, ⟪n, y⟫ = 0 → ‖y‖ = 1 → v s y = s := by
  obtain ⟨η, hη, ρ, hr, hc⟩ := comparison_from_circle hdir hext hsch hl hh hF hell hd
  refine ⟨ρ, hr, ?_⟩
  intro h hs n hn
  obtain ⟨i, hi⟩ := direction_frame hn
  let R := Complex.orthonormalBasisOneI.repr
  let j := i.comp R.toLinearIsometry
  have hj (w) : ⟪n, w⟫ = 0 ↔ ∃ z, j z = w := by
    rw [hi]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨R.symm z, congrArg i (R.apply_symm_apply z)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨R z, rfl⟩
  have ha : diskAngular (fun _ => 0) η := by
    simp only [diskAngular, abs_zero, deriv_const', deriv_const, sub_self]
    exact ⟨fun _ => hη.le, contDiff_const, fun _ => ⟨hη.le, hη.le⟩,
      fun t s => mul_nonneg hη.le (Real.rpow_nonneg (abs_nonneg _) _)⟩
  obtain ⟨v, hv, hb, _⟩ := hc h hs n j _ hn hj continuous_const ha
  refine ⟨v, hv, ?_⟩
  intro s ht y hy hy'
  obtain ⟨z, rfl⟩ := (hj _).mp hy
  rw [j.norm_map] at hy'
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hy'⟩
  exact (hb s ht w).trans (zero_add s)

end RemovableSingularityLean.FiniteGenus
