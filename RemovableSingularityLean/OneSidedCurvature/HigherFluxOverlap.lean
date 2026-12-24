/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherSpinBound
import RemovableSingularityLean.OneSidedCurvature.HigherOrientation
import Mathlib.Tactic.Ring

/-!
# Equality of the ambient fluxes on a chart overlap

§4. First compare both forms on the directions of the
first frame. The trace pairing preserves the logarithmic derivative
and the commutator gives the determinant factor for the angular form.
The quarter turn absorbs that factor in the second frame.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology Matrix
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ
local notation "J" => (!![0, -1; 1, 0] : Mat)

variable {P : Mat} {ε : ℝ} {E : Fin 2 → Plane → E3} {p : Plane}

private theorem flux_log_change (hp : P.transpose * P = 1) (hε : ε * ε = 1)
    {a b X Y a' b' X' Y' : ℝ}
    (ht : (!![a',b';b',-a'] : Mat) = ε • (P * !![a,b;b,-a] * P.transpose))
    (hw : (!![X',Y';Y',-X'] : Mat) = ε • (P * !![X,Y;Y,-X] * P.transpose)) :
    a' * X' + b' * Y' = a * X + b * Y := by
  have he (a b X Y : ℝ) :
      (!![a,b;b,-a] * !![X,Y;Y,-X] : Mat).trace = 2 * (a * X + b * Y) := by
    simp [Matrix.trace_fin_two]
    ring
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [← he, ← he, ht, hw, smul_mul_assoc, mul_smul_comm, smul_smul, hε, one_smul,
    ← mul_assoc, ← mul_assoc, mul_assoc (P * _), hp, mul_one, mul_assoc P,
    Matrix.trace_mul_cycle, hp, one_mul]

private theorem flux_components_frame {u w : Fin 2 → E3}
    (hw : ∀ i, w i = ∑ j, P i j • u j) (Q : E3 →L[ℝ] Plane) (Z : Vec) :
    higherComponents (fun i => Q (w i)) Z = P *ᵥ higherComponents (fun i => Q (u i)) Z := by
  ext i
  simp [higherComponents, Matrix.mulVec, dotProduct, hw, Fin.sum_univ_two]
  ring

private theorem flux_ambient_frame {u w : Fin 2 → E3} (hp : P.transpose * P = 1)
    (hw : ∀ i, w i = ∑ j, P i j • u j) (Z : Vec) :
    higherAmbient w (P *ᵥ Z) = higherAmbient u Z := by
  unfold higherAmbient
  simp_rw [hw, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  have h : P.transpose *ᵥ (P *ᵥ Z) = Z := by rw [Matrix.mulVec_mulVec, hp, one_mulVec]
  simp_rw [mul_comm _ (P _ j)]
  exact congrArg (fun c : ℝ => c • u j) (congrFun h j)

private theorem flux_entries {T : Mat} {dT : Fin 2 → Mat}
    (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : ∀ᶠ z in 𝓝 p, Orthonormal ℝ (fun i => E i z))
    (ht : T = !![T 0 0, T 0 1; T 0 1, -T 0 0])
    (hdt : ∀ k, dT k = !![dT k 0 0, dT k 0 1; dT k 0 1, -dT k 0 0])
    (u : Fin 2 → Plane) (i : Fin 2) :
    let a := T 0 0
    let b := T 0 1
    let da := fun k => dT k 0 0
    let db := fun k => dT k 0 1
    let X := higherComponents u (da - (2*b) • higherSpin E p)
    let Y := higherComponents u (db + (2*a) • higherSpin E p)
    higherCovariant T dT E p (u i) = !![X i, Y i; Y i, -X i] := by
  intro a b da db X Y
  have hl : higherComponents u (higherSpin E p) =
      fun i => higherConnection E p (u i) 0 1 := higher_connection_lift u E p
  have hh := higher_covariant_lift u a b da db (higherSpin E p)
  unfold X Y
  rw [hh.1, hh.2, hl, ht, show dT = _ from funext hdt]
  exact higher_covariant_entries hd he a b da db (u i)

/-- Equality of the ambient logarithmic gradient and the rotated angular
flux at a common point. The covariant transformation law only needs to
be tested on the two vectors of the first frame. -/
theorem higher_flux_overlap {p q : Plane} {Q₁ Q₂ : E3 →L[ℝ] Plane}
    {E₁ E₂ : Fin 2 → Plane → E3} {T₁ T₂ : Mat} {dT₁ dT₂ : Fin 2 → Mat}
    (V : ℝ) (hp : P.transpose * P = 1) (hε : ε * ε = 1)
    (hexp : ∀ i, E₂ i q = ∑ j, P i j • E₁ j p)
    (hd₁ : ∀ i, DifferentiableAt ℝ (E₁ i) p)
    (he₁ : ∀ᶠ z in 𝓝 p, Orthonormal ℝ (fun i => E₁ i z))
    (hd₂ : ∀ i, DifferentiableAt ℝ (E₂ i) q)
    (he₂ : ∀ᶠ z in 𝓝 q, Orthonormal ℝ (fun i => E₂ i z))
    (ht₁ : T₁ = !![T₁ 0 0, T₁ 0 1; T₁ 0 1, -T₁ 0 0])
    (hdt₁ : ∀ k, dT₁ k = !![dT₁ k 0 0, dT₁ k 0 1; dT₁ k 0 1, -dT₁ k 0 0])
    (ht₂ : T₂ = !![T₂ 0 0, T₂ 0 1; T₂ 0 1, -T₂ 0 0])
    (hdt₂ : ∀ k, dT₂ k = !![dT₂ k 0 0, dT₂ k 0 1; dT₂ k 0 1, -dT₂ k 0 0])
    (ht : T₂ = ε • (P * T₁ * P.transpose))
    (hcov : ∀ i, higherCovariant T₂ dT₂ E₂ q (Q₂ (E₁ i p)) =
      ε • (P * higherCovariant T₁ dT₁ E₁ p (Q₁ (E₁ i p)) * P.transpose)) :
    let a₁ := T₁ 0 0
    let b₁ := T₁ 0 1
    let a₂ := T₂ 0 0
    let b₂ := T₂ 0 1
    let da₁ := fun k => dT₁ k 0 0
    let db₁ := fun k => dT₁ k 0 1
    let da₂ := fun k => dT₂ k 0 0
    let db₂ := fun k => dT₂ k 0 1
    let X₁ := da₁ - (2*b₁) • higherSpin E₁ p
    let Y₁ := db₁ + (2*a₁) • higherSpin E₁ p
    let X₂ := da₂ - (2*b₂) • higherSpin E₂ q
    let Y₂ := db₂ + (2*a₂) • higherSpin E₂ q
    higherLift Q₂ E₂ q (higherLog a₂ b₂ V da₂ db₂) =
      higherLift Q₁ E₁ p (higherLog a₁ b₁ V da₁ db₁) ∧
    higherTurn Q₂ E₂ q (higherAngular a₂ b₂ V X₂ Y₂) =
      higherTurn Q₁ E₁ p (higherAngular a₁ b₁ V X₁ Y₁) := by
  intro a₁ b₁ a₂ b₂ da₁ db₁ da₂ db₂ X₁ Y₁ X₂ Y₂
  let u := fun i => E₁ i p
  let w := fun i => E₂ i q
  let v₁ := fun i => Q₁ (u i)
  let v₂ := fun i => Q₂ (u i)
  have ht' : (!![a₂,b₂;b₂,-a₂] : Mat) = ε • (P * !![a₁,b₁;b₁,-a₁] * P.transpose) := by
    exact ht₂.symm.trans (ht.trans (congrArg (fun A => ε • (P * A * P.transpose)) ht₁))
  have hd (i) :
      let x := higherComponents v₁ X₁ i
      let y := higherComponents v₁ Y₁ i
      let x' := higherComponents v₂ X₂ i
      let y' := higherComponents v₂ Y₂ i
      (!![x',y';y',-x'] : Mat) = ε • (P * !![x,y;y,-x] * P.transpose) := by
    have H := hcov i
    change higherCovariant T₂ dT₂ E₂ q (v₂ i) =
      ε • (P * higherCovariant T₁ dT₁ E₁ p (v₁ i) * P.transpose) at H
    rw [flux_entries hd₁ he₁ ht₁ hdt₁ v₁ i, flux_entries hd₂ he₂ ht₂ hdt₂ v₂ i] at H
    exact H
  have hlog : higherComponents v₂ (higherLog a₂ b₂ V da₂ db₂) =
      higherComponents v₁ (higherLog a₁ b₁ V da₁ db₁) := by
    rw [← (higher_log_covariant _ _ _ _ _ (higherSpin E₂ q)).1,
      ← (higher_log_covariant a₁ b₁ V da₁ db₁ (higherSpin E₁ p)).1, higher_log_lift,
      higher_log_lift]
    ext i
    exact congrArg (fun x : ℝ => (V ^ 2)⁻¹ * x) (flux_log_change hp hε ht' (hd i))
  have hang : higherComponents v₂ (higherAngular a₂ b₂ V X₂ Y₂) =
      P.det • higherComponents v₁ (higherAngular a₁ b₁ V X₁ Y₁) := by
    rw [higher_angular_lift, higher_angular_lift]
    ext i
    simp only [higherAngular, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [higher_angular_change hp hε ht' (hd i), mul_left_comm]
  have hframe := flux_components_frame (u := u) (w := w) hexp Q₂
  have hamb := flux_ambient_frame (u := u) (w := w) hp hexp
  constructor
  · rw [higherLift, hframe, hlog, hamb]
    rfl
  · rw [higherTurn, hframe, hang, Matrix.mulVec_smul, higher_rotated_change hp, hamb]
    rfl

end RemovableSingularityLean.OneSidedCurvature
