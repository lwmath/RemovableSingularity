/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Anisotropic integrands

§1. A unit normal modulo sign specifies an unoriented
two-plane. We work directly with the even one-homogeneous function on the
tangent bundle, including its value zero on the zero section.
-/

public section

open scoped Bundle ContDiff Manifold
open Bundle

noncomputable section

namespace RemovableSingularityLean

/-- Model space of the ambient three-manifold. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- Extra slots for evaluating derivatives of order at most three. -/
abbrev SlotFunction (N : Type*) [EMetricSpace N] [ChartedSpace E3 N] :=
  (x : N) → TangentSpace I₃ x → (Fin 3 → TangentSpace I₃ x) → ℝ

/-- Differentiate in the normal variable with the direction in slot `i`. -/
@[expose] def vertical (i : Fin 3) (f : SlotFunction N) : SlotFunction N :=
  fun x ν w => fderiv ℝ (fun v => f x v w) ν (w i)

/-- Horizontal differentiation. Extend the normal and all evaluation
directions in a local frame, then subtract the variation of the fiber
arguments given by their Levi-Civita covariant derivatives. -/
@[expose] def horizontal (i : Fin 3) (f : SlotFunction N) : SlotFunction N :=
  letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  fun x ν w =>
    let ext := fun (v : TangentSpace I₃ x) => FiberBundle.extend E3 v
    let dv := fun (v : TangentSpace I₃ x) =>
      CovariantDerivative.leviCivitaConnection I₃ N (ext v) x (w i)
    mvfderiv I₃ (fun y => f y (ext ν y) (fun j => ext (w j) y)) x (w i) -
      fderiv ℝ (fun q : TangentSpace I₃ x × (Fin 3 → TangentSpace I₃ x) => f x q.1 q.2)
        (ν, w) (dv ν, fun j => dv (w j))

/-- The order-one through order-three sum in H2. Directions are chosen
independently for each term, giving the sum of the multilinear operator norms. -/
@[expose] def mixed_derivatives_bounded (G : (x : N) → TangentSpace I₃ x → ℝ)
    (x : N) (ν : TangentSpace I₃ x) (B : ℝ) : Prop :=
  let f : SlotFunction N := fun y v _ => G y v
  ∀ w : Fin 9 → Fin 3 → TangentSpace I₃ x, (∀ i j, ‖w i j‖ = 1) →
    |horizontal 0 f x ν (w 0)| + |vertical 0 f x ν (w 1)| +
    |horizontal 0 (horizontal 1 f) x ν (w 2)| +
    |horizontal 0 (vertical 1 f) x ν (w 3)| +
    |vertical 0 (vertical 1 f) x ν (w 4)| +
    |horizontal 0 (horizontal 1 (horizontal 2 f)) x ν (w 5)| +
    |horizontal 0 (horizontal 1 (vertical 2 f)) x ν (w 6)| +
    |horizontal 0 (vertical 1 (vertical 2 f)) x ν (w 7)| +
    |vertical 0 (vertical 1 (vertical 2 f)) x ν (w 8)| ≤ B

/-- The even extension and H1–H3, using one constant for all three bounds.
The vertical Hessian is evaluated directly on the orthogonal complement. -/
@[expose] def elliptic_integrand (G : (x : N) → TangentSpace I₃ x → ℝ) : Prop :=
  (∀ (x : N) (v : TangentSpace I₃ x) (t : ℝ), G x (t • v) = |t| * G x v) ∧
  (∀ (x : N) (v : TangentSpace I₃ x), v ≠ 0 →
    ContMDiffAt ((I₃).prod 𝓘(ℝ, E3)) 𝓘(ℝ, ℝ) 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨x, v⟩) ∧
  ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ (x : N) (ν : TangentSpace I₃ x), ‖ν‖ = 1 →
    (l ≤ G x ν ∧ G x ν ≤ l⁻¹) ∧ mixed_derivatives_bounded G x ν l⁻¹ ∧
    ∀ v : TangentSpace I₃ x, inner ℝ ν v = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) ν v v

namespace elliptic_integrand

variable {G : (x : N) → TangentSpace I₃ x → ℝ} (h : elliptic_integrand G)

include h

theorem map_zero (x : N) : G x 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using h.1 x 0 0

/-- The value attached to an unoriented plane is independent of normal sign. -/
theorem map_neg (x : N) (v : TangentSpace I₃ x) : G x (-v) = G x v := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h.1 x v (-1)

/-- Extend H1 to vectors of arbitrary length, including the zero vector. -/
theorem comparable :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ (x : N) (v : TangentSpace I₃ x),
      l * ‖v‖ ≤ G x v ∧ G x v ≤ l⁻¹ * ‖v‖ := by
  obtain ⟨l, hl, hl₁, hb⟩ := h.2.2
  refine ⟨l, hl, hl₁, fun x v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, h.map_zero x, norm_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨hlo, hhi⟩ := (hb x _ hn).1
  have hscale := h.1 x (‖v‖⁻¹ • v) ‖v‖
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hv), abs_of_nonneg (norm_nonneg _), mul_comm] at hscale
  rw [hscale]
  exact ⟨mul_le_mul_of_nonneg_right hlo (norm_nonneg _),
    mul_le_mul_of_nonneg_right hhi (norm_nonneg _)⟩

theorem pos (x : N) {v : TangentSpace I₃ x} (hv : v ≠ 0) : 0 < G x v := by
  obtain ⟨l, hl, _, hb⟩ := h.comparable
  exact (mul_pos hl (norm_pos_iff.mpr hv)).trans_le (hb x v).1

/-- Strict positivity of the normal Hessian holds in nonzero tangent directions. -/
theorem hessian_pos (x : N) {ν v : TangentSpace I₃ x} (hν : ‖ν‖ = 1)
    (horth : inner ℝ ν v = 0) (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (G x)) ν v v := by
  obtain ⟨l, hl, _, hb⟩ := h.2.2
  exact (mul_pos hl (pow_pos (norm_pos_iff.mpr hv) _)).trans_le ((hb x ν hν).2.2 v horth)

end elliptic_integrand

end RemovableSingularityLean
