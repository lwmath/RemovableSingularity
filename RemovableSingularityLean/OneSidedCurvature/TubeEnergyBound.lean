/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyAbsorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise stability comparison for the three projected components

§4. Combine the exact energy identity with the row
estimate and the three errors of the corrected Jacobi equations.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_energy_bound {C L c l K : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (hc : 0 < c) (hl : 0 < l) (hK : 0 ≤ K)
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hs : ∀ u v, P u v = P v u)
    {f h d : ℝ} {a : E3} {v : Fin 3 → ℝ} {X : Fin 3 → E3}
    {R : Fin 3 → E3 →L[ℝ] ℝ} {g : Fin 3 → ℝ}
    (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hv : (∑ i, v i ^ 2) = f ^ 2) (hx : (∑ i, v i • X i) = f • a)
    (hcomp : ∀ i, |v i| ≤ f) (hgrad : ∀ i, ‖X i‖ ≤ d + 6 * L * f)
    (herr : ∀ i, ‖R i‖ ≤ C * (f + |h|) ∧ |g i| ≤ C * (d + f + |h|))
    (hang : c * d ^ 2 - l * (f ^ 2 + h ^ 2) ≤ (∑ i, P (X i) (X i)) - P a a)
    (q z : ℝ) (G : E3) (hp : P G G ≤ K * ‖G‖ ^ 2) :
    let T := fun i => z ^ 2 • X i + (2 * z * v i) • G
    let J := fun i => P (X i) (T i) - q * v i * (z ^ 2 * v i) - R i (T i) + g i * (z ^ 2 * v i)
    let B₀ := K + l + 2 * (18 * C ^ 2 / c + 3 * C * (6 * L + 2))
    let Q := P (z • a + f • G) (z • a + f • G) - q * (z * f) ^ 2
    Q - (∑ i, J i) ≤ B₀ * (z ^ 2 + ‖G‖ ^ 2) * (f ^ 2 + h ^ 2) - c / 2 * (z ^ 2 * d ^ 2) := by
  intro T J B₀ Q
  have he (i) := tube_energy_error hC hL hf hd (hcomp i) (hgrad i) (herr i).1 (herr i).2 z G
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  refine (tube_energy_compare hs hv hx q z G R g).trans_le ?_
  exact (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left hp (sq_nonneg f))
    (mul_le_mul_of_nonneg_left hang (sq_nonneg z))) hsum).trans
      (tube_energy_absorb hC hL hc hl hK)

end RemovableSingularityLean.OneSidedCurvature
