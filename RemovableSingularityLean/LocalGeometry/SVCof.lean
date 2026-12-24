/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCofChain
public import RemovableSingularityLean.LocalGeometry.SVCofPoly
public import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Ring

/-!
# Pointwise second variation at a normal velocity

§2. The mixed and area terms are retained for integration
by parts. This identity only uses the two tangential columns of the
ambient derivative, regardless of the choice of extension.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
variable {n g : E3} {e : Fin 2 → E3} {T : E3 →L[ℝ] E3} {u : ℝ}
variable {F : E3 → E3 → ℝ} {Y : E3 → E3} {x : E3}

private theorem sv_hessian_expand (P : E3 × E3 →L[ℝ] E3 × E3 →L[ℝ] ℝ)
    (hs : ∀ v w, P v w = P w v)
    (hr : ∀ v, P (0, n) (0, v) = 0) (u H : ℝ) (g : E3) :
    P (u • n, (u * H) • n - g) (u • n, (u * H) • n - g) =
      P (0, g) (0, g) - 2 * u * P (n, 0) (0, g) +
      u ^ 2 * P (n, 0) (n, 0) + 2 * u ^ 2 * H * P (n, 0) (0, n) := by
  have he : (u • n, (u * H) • n - g) =
      u • (n, (0 : E3)) + (u * H) • ((0 : E3), n) - (0, g) := by
    ext1 <;> simp
  rw [he]
  simp only [map_sub, map_add, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hr]
  rw [hs (0, g) (n, 0), hs (0, n) (n, 0), hs (0, g) (0, n), hr]
  ring

private theorem sv_linear_expand (P : E3 × E3 →L[ℝ] ℝ) (u K : ℝ) (n b : E3) :
    P (0, (u ^ 2 * K) • n - (2 * u) • b) =
      u ^ 2 * K * P (0, n) - 2 * u * P (0, b) := by
  have he : ((0 : E3), (u ^ 2 * K) • n - (2 * u) • b) =
      (u ^ 2 * K) • ((0 : E3), n) - (2 * u) • ((0 : E3), b) := by
    ext1 <;> simp
  rw [he, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Normal variation before cancellation of divergences. The coefficient K
is twice the determinant of the shape endomorphism. -/
theorem sv_second_variation
    (hc : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hs : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫) (hz : T n = 0) (hg : ⟪n, g⟫ = 0)
    (hy : Y x = u • n)
    (hd : ∀ v, ⟪n, v⟫ = 0 → D Y x v = u • T v + ⟪g, v⟫ • n) :
    let H := ∑ i, ⟪e i, T (e i)⟫
    let K := H ^ 2 - ∑ i, ‖T (e i)‖ ^ 2
    let f := Function.uncurry F
    secondVariationDensity F Y x n = joP F (x, n) g g -
      2 * u * D (D f) (x, n) (n, 0) (0, g) + u ^ 2 * D (D f) (x, n) (n, 0) (n, 0) +
      2 * u ^ 2 * H * D (D f) (x, n) (n, 0) (0, n) + u ^ 2 * K * D f (x, n) (0, n) -
      2 * u * D f (x, n) (0, H • g - T g) := by
  intro H K f
  have hc' : ContDiffAt ℝ 2 f (x, n) := hc.of_le (by decide)
  have hv (v w) : joP F (x, n) v w = D (D f) (x, n) (0, v) (0, w) :=
    chart_vertical_hessian hc' v w
  have hr (v) : D (D f) (x, n) (0, n) (0, v) = 0 :=
    (hv n v).symm.trans (joP_radial hc hh v).1
  have h := sv_cofactor_chain (Y := Y) hc' (sv_cofactor_polynomial hn he ht hs hz hg hd)
  rw [h, hy, sv_hessian_expand _ (hc'.isSymmSndFDerivAt (by norm_num)) hr,
    sv_linear_expand, hv, ← add_sub_assoc]

end RemovableSingularityLean.LocalGeometry
