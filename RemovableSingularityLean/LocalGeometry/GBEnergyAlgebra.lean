/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar elliptic control by the signed Jacobian

§2. For a matrix with bounded elliptic contraction and
bounded skew part, each entry is controlled up to a single negative
Jacobian. Its coefficient is exactly one even for variable ellipticity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem energy_young {ν : ℝ} (hν : 0 < ν) (B u v : ℝ) :
    B * (|u| + |v|) ≤ ν * (u ^ 2 + v ^ 2) + B ^ 2 / ν := by
  apply (mul_le_mul_iff_left₀ hν).mp
  rw [add_mul, div_mul_cancel₀ _ hν.ne']
  linarith only [sq_nonneg (B - ν * |u|), sq_nonneg (B - ν * |v|),
    mul_nonneg (sq_nonneg ν) (sq_nonneg u), mul_nonneg (sq_nonneg ν) (sq_nonneg v),
    congrArg (ν ^ 2 * ·) (sq_abs u), congrArg (ν ^ 2 * ·) (sq_abs v)]

private theorem energy_row {ν K B a b c d p q r t : ℝ}
    (hν : 0 < ν) (hK : 0 < K) (hB : 0 ≤ B)
    (hb : |b| ≤ K) (hd : |d| ≤ K) (hnd : ν ≤ d)
    (hell : ν * (p ^ 2 + q ^ 2) ≤ a * p * p + b * p * q + (c * q * p + d * q * q))
    (htrace : |a * p + b * r + (c * q + d * t)| ≤ B) (hskew : |q - r| ≤ B) :
    |p| + |q| + (p * t - q * r) ≤ (B + K * B + K) ^ 2 / ν / ν := by
  let L := B + K * B + K
  have he : ν * (p ^ 2 + q ^ 2) + d * (p * t - q * r) ≤
      p * (a * p + b * r + (c * q + d * t)) + p * (b * (q-r)) + q * (d * (q-r)) := by
    linarith only [hell]
  have hb' : |b * (q-r)| ≤ K * B := by rw [abs_mul]; gcongr
  have hd' : |d * (q-r)| ≤ K * B := by rw [abs_mul]; gcongr
  have hmul {x y z : ℝ} (h : |y| ≤ z) : x * y ≤ |x| * z :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  have ht := he.trans (add_le_add (add_le_add (hmul (x := p) htrace)
    (hmul (x := p) hb')) (hmul (x := q) hd'))
  have hd0 := hν.trans_le hnd
  apply (mul_le_mul_iff_left₀ hd0).mp
  have hL : B * (|p| + |q|) + (K * B + K) * (|p| + |q|) ≤
      ν * (p ^ 2 + q ^ 2) + L ^ 2 / ν := by
    rw [← add_mul, ← add_assoc]
    exact energy_young hν L p q
  have hdK : d ≤ K := (le_abs_self _).trans hd
  calc
    _ ≤ L ^ 2 / ν := by
      linarith only [hL, ht, mul_nonneg hB (abs_nonneg q),
        mul_le_mul_of_nonneg_right hdK (add_nonneg (abs_nonneg p) (abs_nonneg q))]
    _ = L ^ 2 / ν / ν * ν := (div_mul_cancel₀ _ hν.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hnd (by positivity)

/-- Algebra for a localized gradient. Index one denotes the direction
of differentiation, and index two the scalar component. -/
theorem graphbound_entry_det {ν K B : ℝ} (hν : 0 < ν) (hK : 0 < K) (hB : 0 ≤ B)
    {A : Matrix (Fin 2) (Fin 2) ℝ} {F : Fin 2 → Fin 2 → ℝ}
    (ha : ∀ i j, |A i j| ≤ K)
    (hell : ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A i j * w i * w j)
    (htrace : |∑ i, ∑ j, A i j * F i j| ≤ B)
    (hskew : |F 1 0 - F 0 1| ≤ B) (i j : Fin 2) :
    |F i j| + (F 0 0 * F 1 1 - F 1 0 * F 0 1) ≤ (B + K * B + K) ^ 2 / ν / ν := by
  have he (u v : ℝ) : ν * (u ^ 2 + v ^ 2) ≤
      A 0 0 * u * u + A 0 1 * u * v + (A 1 0 * v * u + A 1 1 * v * v) := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hell !₂[u, v]
  have hd : ν ≤ A 1 1 := by simpa using he 0 1
  have ha0 : ν ≤ A 0 0 := by simpa using he 1 0
  simp only [Fin.sum_univ_two] at htrace
  have hp := energy_row hν hK hB (ha 0 1) (ha 1 1) hd (he (F 0 0) (F 1 0)) htrace hskew
  have ht := energy_row (p := F 1 1) (q := F 0 1) (r := F 1 0) (t := F 0 0)
    (a := A 1 1) (c := A 0 1) hν hK hB (ha 1 0) (ha 0 0) ha0
    (by linarith only [he (F 0 1) (F 1 1)])
    (by convert htrace using 2; ring) (by rwa [abs_sub_comm])
  rw [mul_comm (F 1 1), mul_comm (F 0 1)] at ht
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    linarith only [hp, ht, abs_nonneg (F 0 0), abs_nonneg (F 1 1),
      abs_nonneg (F 0 1), abs_nonneg (F 1 0)]

end RemovableSingularityLean.LocalGeometry
