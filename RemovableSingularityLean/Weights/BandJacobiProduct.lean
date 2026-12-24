/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JOFrame
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pointwise Jacobi product identity

§6. In an orthonormal tangent frame, the
derivative of the coefficient divided by the positive height produces
one mixed contraction and one quadratic term in the height gradient.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry
open scoped RealInnerProductSpace

theorem band_jacobi_product {F : E3 → E3 → ℝ} {x n g v : E3} {e A B : Fin 2 → E3}
    {h : ℝ} (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hgt : ⟪n, g⟫ = 0) (hvt : ⟪n, v⟫ = 0) (hh : 0 < h) (c : ℝ) :
    let r := ‖x‖
    let Y := (r / h) • g
    let P := joP F (x, n);
    -(r ^ 2) * joDiv F (x, n) e A ((c / h) • g)
      (fun j => (c / h) • B j + ((⟪v, e j⟫ / h - c * ⟪g, e j⟫ / h ^ 2) • g)) =
      c * (r ^ 2 * joQ F (x, n) e A + P Y Y - r ^ 2 * joJacobi F (x, n) e A h g B / h) -
        P Y (r • v) := by
  intro r Y P
  have htrace {w : E3} (hw : ⟪n, w⟫ = 0) :
      (∑ j, ⟪w, e j⟫ * P (e j) g) = P g w := by
    have H := congrArg (fun z => P z g) (jo_tangent_expansion hn he ht hw)
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul] at H
    exact H.trans (joP_symmetric hg w g)
  have hprod : joDiv F (x, n) e A ((c / h) • g)
      (fun j => (c / h) • B j + ((⟪v, e j⟫ / h - c * ⟪g, e j⟫ / h ^ 2) • g)) =
      c / h * joDiv F (x, n) e A g B + 1 / h * P g v - c / h ^ 2 * P g g := by
    rw [← htrace hvt, ← htrace hgt]
    simp only [joDiv, P, Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
    ring
  rw [hprod, joJacobi]
  simp only [Y, map_smul, smul_apply, smul_eq_mul]
  field_simp
  ring

end RemovableSingularityLean.Weights
