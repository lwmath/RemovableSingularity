/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The moving frame on a graph

§4. Differentiate the orthonormality identities
once. The alternating product of the two frame derivatives in the
exterior derivative of the connection form is minus the Gauss determinant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {p : Plane} {N : Plane → E3} {E : Fin 2 → Plane → E3}

@[expose] noncomputable def higherChartShape (Q : E3 →L[ℝ] Plane) (N : Plane → E3)
    (E : Fin 2 → Plane → E3) (p : Plane) : Mat :=
  Matrix.of fun i j => ⟪D N p (Q (E i p)), E j p⟫

@[expose] noncomputable def higherConnection (E : Fin 2 → Plane → E3)
    (p v : Plane) : Mat :=
  Matrix.of fun i j => ⟪D (E i) p v, E j p⟫

private theorem higher_inner_const {U W : Plane → E3} {c : ℝ}
    (hu : DifferentiableAt ℝ U p) (hw : DifferentiableAt ℝ W p)
    (hc : ∀ᶠ y in 𝓝 p, ⟪U y,W y⟫ = c) (v : Plane) :
    ⟪U p,D W p v⟫ + ⟪D U p v,W p⟫ = 0 :=
  DFunLike.congr_fun ((hu.hasFDerivAt.inner ℝ hw.hasFDerivAt).unique
    ((hasFDerivAt_const c p).congr_of_eventuallyEq hc)) v

theorem higher_connection_skew (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : ∀ᶠ y in 𝓝 p, Orthonormal ℝ (fun i => E i y)) (v : Plane) (i j : Fin 2) :
    higherConnection E p v i j = -higherConnection E p v j i := by
  have hc := higher_inner_const (hd i) (hd j)
    (c := if i = j then 1 else 0) (he.mono fun _ hy => orthonormal_iff_ite.mp hy i j) v
  rw [real_inner_comm _ (E i p)] at hc
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hc)

theorem higher_frame_split (hn : ‖N p‖ = 1) (hN : DifferentiableAt ℝ N p)
    (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : Orthonormal ℝ (fun i => E i p)) (ht : ∀ᶠ y in 𝓝 p, ∀ i, ⟪N y,E i y⟫ = 0)
    (v : Plane) (i : Fin 2) :
    D (E i) p v = (∑ j, higherConnection E p v i j • E j p) -
      ⟪D N p v,E i p⟫ • N p := by
  have h := higher_inner_const hN (hd i) (ht.mono fun _ hy => hy i) v
  have h' : ⟪N p,D (E i) p v + ⟪D N p v,E i p⟫ • N p⟫ = 0 := by
    rwa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [eq_sub_iff_add_eq]
  have h'' := jo_tangent_expansion hn he ht.self_of_nhds h'
  simp only [inner_add_left, real_inner_smul_left, ht.self_of_nhds, mul_zero, add_zero] at h''
  exact h''.symm

/-- The order of the two terms is that of d⟪dE₀,E₁⟫. -/
theorem higher_connection_curvature (hn : ‖N p‖ = 1) (hN : DifferentiableAt ℝ N p)
    (hd : ∀ i, DifferentiableAt ℝ (E i) p)
    (he : ∀ᶠ y in 𝓝 p, Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝 p, ∀ i, ⟪N y,E i y⟫ = 0) (Q : E3 →L[ℝ] Plane) :
    let v := fun i => Q (E i p)
    ⟪D (E 0) p (v 1), D (E 1) p (v 0)⟫ - ⟪D (E 0) p (v 0), D (E 1) p (v 1)⟫ =
      -(higherChartShape Q N E p).det := by
  intro v
  have hz (w : Plane) (i : Fin 2) : higherConnection E p w i i = 0 := by
    linarith only [higher_connection_skew hd he w i i]
  have hperp (i) : ⟪E i p,N p⟫ = 0 := (real_inner_comm _ _).trans (ht.self_of_nhds i)
  have he' : ⟪E 1 p,E 0 p⟫ = 0 := he.self_of_nhds.2 (by decide : (1 : Fin 2) ≠ 0)
  have hpair (w z : Plane) :
      ⟪D (E 0) p w, D (E 1) p z⟫ = ⟪D N p w,E 0 p⟫ * ⟪D N p z,E 1 p⟫ := by
    rw [higher_frame_split hn hN hd he.self_of_nhds ht w 0,
      higher_frame_split hn hN hd he.self_of_nhds ht z 1]
    simp only [Fin.sum_univ_two, hz, zero_smul, zero_add, add_zero,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      he', hperp, ht.self_of_nhds, real_inner_self_eq_norm_sq, hn]
    ring
  rw [hpair, hpair, Matrix.det_fin_two]
  simp only [higherChartShape, Matrix.of_apply, v]
  ring

end RemovableSingularityLean.OneSidedCurvature
