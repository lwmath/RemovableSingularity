/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeakShape
public import RemovableSingularityLean.OneSidedCurvature.HigherCodazzi
import Mathlib.Tactic.Ring

/-!
# Weak differentiation of the centered shape tensor

§4. Expand an entry as four entries of the shape
operator times C¹ coefficients and the mixed trace term. This uses
only weak first derivatives of the continuous shape entries.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (Ω t)

variable {r : ℝ} {q : ℝ≥0∞} {A B : Plane → Mat} {H : Plane → ℝ}
    {dA : Plane → Fin 2 → Mat}

/-- Component derivatives in the coordinate directions of the graph. -/
@[expose] noncomputable def higherPartial (B : Plane → Mat) (x : Plane) (k : Fin 2) : Mat :=
  Matrix.of fun i j => D (fun y => B y i j) x (e k)

theorem higher_weak_tensor (hp : 1 ≤ q)
    (ha : ∀ i j, ContinuousOn (fun x => A x i j) (K r))
    (hb : ∀ i j, ∀ x ∈ K r, ContDiffAt ℝ 1 (fun y => B y i j) x)
    (hh : ∀ x ∈ K r, ContDiffAt ℝ 1 H x)
    (hw : ∀ k i j, MemLp (fun x => dA x k i j) q (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω r →
        (∫ x in Ω r, dA x k i j * φ x) = -(∫ x in Ω r, A x i j * D φ x (e k))) :
    let T := fun x => B x * A x * B x + (H x / 2) • (1 : Mat)
    let dT := fun x k => higherTensorDeriv (B x) (A x) (higherPartial B x k) (dA x k) (D H x (e k))
    ∀ k i j, MemLp (fun x => dT x k i j) q (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω r →
        (∫ x in Ω r, dT x k i j * φ x) = -(∫ x in Ω r, T x i j * D φ x (e k)) := by
  intro T dT k i j
  let u : Option (Fin 2 × Fin 2) → Plane → ℝ
    | none => fun _ => 1
    | some z => fun x => A x z.1 z.2
  let g : Option (Fin 2 × Fin 2) → Plane → ℝ
    | none => fun _ => 0
    | some z => fun x => dA x k z.1 z.2
  let a : Option (Fin 2 × Fin 2) → Plane → ℝ
    | none => fun x => H x * ((1 : Mat) i j / 2)
    | some z => fun x => B x i z.1 * B x z.2 j
  refine weak_shape_sum (u := u) (g := g) (a := a) (A := fun x => T x i j)
    (T := fun x => dT x k i j) hp (e k) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|z)
    · exact continuousOn_const
    · exact ha _ _
  · rintro (_|z)
    · exact MemLp.zero
    · exact (hw k z.1 z.2).1
  · rintro (_|z) x hx
    · exact (hh x hx).mul contDiffAt_const
    · exact (hb i z.1 x hx).mul (hb z.2 j x hx)
  · rintro (_|z) ψ hψ hs ht
    · simpa [g,u] using jo_disk_ibp (r := r) (F := fun _ => (1 : ℝ))
        (fun _ _ => contDiffAt_const) (e k) hψ hs ht
    · exact (hw k z.1 z.2).2 ψ hψ hs ht
  · intro x
    simp only [T, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two, u, a]
    ring
  intro x hx
  have hx' := ball_subset_closedBall hx
  have hB (l m) := (hb l m x hx').differentiableAt one_ne_zero
  have h₀ : D (a none) x (e k) = D H x (e k) * ((1 : Mat) i j / 2) := by
    change D (fun y => H y * _) x (e k) = _
    rw [fderiv_mul_const ((hh x hx').differentiableAt one_ne_zero)]
    exact mul_comm _ _
  have hd (z : Fin 2 × Fin 2) : D (a (some z)) x (e k) =
      higherPartial B x k i z.1 * B x z.2 j + B x i z.1 * higherPartial B x k z.2 j := by
    change D ((fun y => B y i z.1) * (fun y => B y z.2 j)) x (e k) = _
    rw [fderiv_mul (hB i z.1) (hB z.2 j)]
    simp only [higherPartial, Matrix.of_apply, add_apply,
      smul_apply, smul_eq_mul]
    ring
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two, h₀, hd]
  simp only [dT, higherTensorDeriv, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, u, a, g]
  ring

end RemovableSingularityLean.OneSidedCurvature
