/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# Local test fields for stationarity

§1 and §3. Cut an ambient variation into fields that
agree on overlapping regions. Two fields are supported inside the
prescribed chart and the remaining field vanishes near the missing point.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Real
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]

/-- Localize a test field around a point and remove a smaller neighborhood
from its support. The two operations agree in the overlap, with a gap
between the cutoff levels and the closed set removed from the support. -/
theorem white_patch_fields {X : (x : N) → TangentSpace I₃ x} {p : N} {U W : Set N}
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hU : IsOpen U) (hp : p ∈ U) (hXW : closure {x | X x ≠ 0} ⊆ W) :
    ∃ (ψ : N → ℝ) (P Q Y : (x : N) → TangentSpace I₃ x),
      ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ ∧ ψ p = 1 ∧ {x | 0 < ψ x} ⊆ U ∧
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)) ∧
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Q x)) ∧
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)) ∧
      closure {x | P x ≠ 0} ⊆ U ∧ closure {x | Q x ≠ 0} ⊆ U ∧
      closure {x | Y x ≠ 0} ⊆ W \ {x | 31 / 32 ≤ ψ x} ∧
      (∀ x, 1 / 8 ≤ ψ x → P x = X x ∧ Q x = Y x) ∧
      (∀ x, ψ x ≤ 7 / 8 → Y x = X x ∧ Q x = P x) ∧
      (∀ x, 15 / 16 ≤ ψ x → Q x = 0 ∧ Y x = 0) := by
  obtain ⟨ψ, -, hψU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I₃) p).mem_iff.mp (hU.mem_nhds hp)
  have hψ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ := ψ.contMDiff.of_le (by simp)
  let χ : N → ℝ := fun x => smoothTransition (8 * ψ x)
  let η : N → ℝ := fun x => smoothTransition (16 * (15 / 16 - ψ x))
  have hχ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 χ := by
    have h : ContDiff ℝ 1 (fun s : ℝ => smoothTransition (8 * s)) :=
      (smoothTransition.contDiff (n := 1)).comp (contDiff_const.mul contDiff_id)
    exact h.contMDiff.comp hψ
  have hη : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 η := by
    have h : ContDiff ℝ 1 (fun s : ℝ => smoothTransition (16 * (15 / 16 - s))) :=
      (smoothTransition.contDiff (n := 1)).comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
    exact h.contMDiff.comp hψ
  let P : (x : N) → TangentSpace I₃ x := fun x => χ x • X x
  let Y : (x : N) → TangentSpace I₃ x := fun x => η x • X x
  let Q : (x : N) → TangentSpace I₃ x := fun x => χ x • Y x
  have hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)) :=
    hη.smul_section hX
  have hloc (Z : (x : N) → TangentSpace I₃ x) : closure {x | χ x • Z x ≠ 0} ⊆ U := by
    refine (closure_mono ?_).trans hψU
    intro x hx hzero
    have hχ0 : χ x = 0 := smoothTransition.zero_of_nonpos (by rw [hzero, mul_zero])
    exact hx (by rw [hχ0, zero_smul])
  have hzero (x) (hx : 15 / 16 ≤ ψ x) : Y x = 0 := by
    have hη0 : η x = 0 := smoothTransition.zero_of_nonpos (by linarith)
    rw [show Y x = η x • X x from rfl, hη0, zero_smul]
  refine ⟨ψ, P, Q, Y, hψ, ψ.eq_one, ?_, hχ.smul_section hX, hχ.smul_section hY, hY,
    hloc X, hloc Y, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hψU (subset_closure (show ψ x ≠ 0 from ne_of_gt hx))
  · have hs : {x | Y x ≠ 0} ⊆ {x | X x ≠ 0} := by
      intro x hx hz
      exact hx (by simp only [Y, hz, smul_zero])
    have ht : closure {x | Y x ≠ 0} ⊆ {x | ψ x ≤ 15 / 16} := by
      refine closure_minimal ?_ (isClosed_le ψ.continuous continuous_const)
      intro x hx
      exact le_of_not_ge (fun h => hx (hzero x h))
    intro x hx
    have h : ψ x ≤ 15 / 16 := ht hx
    exact ⟨hXW (closure_mono hs hx), not_le_of_gt (by linarith : ψ x < 31 / 32)⟩
  · intro x hx
    have hχ1 : χ x = 1 := smoothTransition.one_of_one_le (by linarith)
    simp only [P, Q, hχ1, one_smul, and_self]
  · intro x hx
    have hη1 : η x = 1 := smoothTransition.one_of_one_le (by linarith)
    simp only [P, Q, Y, hη1, one_smul, and_self]
  · intro x hx
    exact ⟨by simp only [Q, hzero x hx, smul_zero], hzero x hx⟩

end RemovableSingularityLean.RemovalCriteria
