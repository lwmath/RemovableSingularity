/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherRecenter
import RemovableSingularityLean.OneSidedCurvature.HigherDerivative
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform entry bounds on a stationary graph

§4. Recenter at each point to identify the scalar V and
control the individual entries in the actual frame on a graph. The
constants are chosen before the surface and graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry FiniteGenus RemovalCriteria Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

private theorem higher_root_entry {P : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ}
    (hs : (higherRoot P).IsSymm) (hsq : higherRoot P * higherRoot P = P)
    (hb : ∀ i, P i i ≤ M) (i j : Fin 2) : |higherRoot P i j| ≤ Real.sqrt M := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ ≤ (higherRoot P * higherRoot P) i i := by
      rw [Matrix.mul_apply]
      simp_rw [hs.apply i _, ← sq]
      exact Finset.single_le_sum (f := fun k => higherRoot P i k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := by rw [hsq]; exact hb i

theorem higher_patch_entries_uniform {l : ℝ} (hl : 0 < l)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F R →
    ∀ {S : Set E3} {p : Plane} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
      {Q : E3 →L[ℝ] Plane} {x : E3},
      embedded_surface S → massStationary F S → X p ∈ K → (∀ᶠ y in 𝓝 p, X y ∈ S) →
      ContDiffAt ℝ 2 X p → ContDiffAt ℝ 1 N p → (∀ᶠ y in 𝓝 p, ‖N y‖ = 1) →
      (∀ᶠ y in 𝓝 p, ∀ v, ⟪N y,D X y v⟫ = 0) → (∀ᶠ y in 𝓝 p, Q (X y - x) = y) →
      (∀ᶠ z in 𝓝[S] (X p), X (Q (z - x)) = z) →
      Orthonormal ℝ (fun i => E i p) → (∀ i, ⟪N p,E i p⟫ = 0) →
      let P := frameHessian (F (X p)) (N p) (fun i => E i p)
      let A := higherChartShape Q N E p
      let H := mixedNormalTrace F (X p) (N p)
      let T := higherTensor P A H
      P.IsSymm ∧ frameElliptic l C P ∧
        T = !![T 0 0, T 0 1; T 0 1, -T 0 0] ∧ higherV T = higherSurfaceV F S (X p) ∧
        (∀ i j, |higherRoot P i j| ≤ C) ∧ (∀ i j, |A i j| ≤ C * higherV T) := by
  let L := R
  obtain ⟨c,_,hc,_,hframe⟩ := higher_frame_bounds_uniform hl hR
  let C := max L (max (Real.sqrt L) c⁻¹)
  have hLC : L ≤ C := le_max_left _ _
  refine ⟨C, hR.trans_le hLC,?_⟩
  intro F hb hh hf hell hjoint
    S p X N E Q x hs hstat hp hx hcX hN hu ht hq hinv he hperp P A H T
  obtain ⟨φ,ν,b,h,hb',hν,hcν,hunit,htν,hA⟩ :=
    higher_recenter hs hx hcX hN hu ht hq hinv he hperp
  have hd := hcν.differentiableAt one_ne_zero
  have hv := higherV_eq_surface hl hb hh hf hell hs hstat h hp hν hd htν b
  have hdata := hframe hb hh hf hell hjoint hs hstat h hp hν hd htν b
  dsimp only at hv hdata
  rw [hb',hA] at hv hdata
  obtain ⟨hsym,_,hsq,_,_,hform,_,hlo,_⟩ := hdata
  have hn := hu.self_of_nhds
  have hp' : X p ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hp
  have hg := hf _ hp' _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hlp : ‖joP F (X p,N p)‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR.le fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hR.le (norm_nonneg _)) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hg (hjoint _ hp _ (by rw [hn]; constructor <;> norm_num)).2.1 a b
  obtain ⟨hP,hEll⟩ := higher_frame_elliptic hg (hell _ hp' _ hn) (hlp.trans hLC) he hperp
  refine ⟨hP,hEll,hform,hv,?_,?_⟩
  · have hdiag (i) : P i i ≤ L := by
      have hh' := ((joP F (X p,N p)) (E i p)).le_of_opNorm_le
        ((joP F (X p,N p)).le_of_opNorm_le hlp (E i p)) (E i p)
      rw [he.1 i,mul_one,mul_one,Real.norm_eq_abs] at hh'
      exact (le_abs_self _).trans hh'
    exact fun i j => (higher_root_entry hsym hsq hdiag i j).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  intro i j
  have ht' : 1 + gapBaseCurvature S (X p) ≤ C * higherV T :=
    ((le_inv_mul_iff₀ hc).mpr hlo).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
  have hn' := higher_normal_deriv_le hs h hν hd hunit htν (b i)
  rw [b.orthonormal.1 i, mul_one] at hn'
  have hab : |A i j| ≤ gapBaseCurvature S (X p) := by
    change |higherChartShape Q N E p i j| ≤ _
    rw [← hA, normalMatrix, Matrix.of_apply, show D φ 0 (b j) = E j p from congrFun hb' j]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [he.1 j,mul_one]
  exact hab.trans ((le_add_of_nonneg_left zero_le_one).trans ht')

/-- Specialization to one integrand by compactness. -/
theorem higher_patch_entries {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {p : Plane} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
      {Q : E3 →L[ℝ] Plane} {x : E3},
      embedded_surface S → massStationary F S → X p ∈ K → (∀ᶠ y in 𝓝 p, X y ∈ S) →
      ContDiffAt ℝ 2 X p → ContDiffAt ℝ 1 N p → (∀ᶠ y in 𝓝 p, ‖N y‖ = 1) →
      (∀ᶠ y in 𝓝 p, ∀ v, ⟪N y,D X y v⟫ = 0) → (∀ᶠ y in 𝓝 p, Q (X y - x) = y) →
      (∀ᶠ z in 𝓝[S] (X p), X (Q (z - x)) = z) →
      Orthonormal ℝ (fun i => E i p) → (∀ i, ⟪N p,E i p⟫ = 0) →
      let P := frameHessian (F (X p)) (N p) (fun i => E i p)
      let A := higherChartShape Q N E p
      let H := mixedNormalTrace F (X p) (N p)
      let T := higherTensor P A H
      P.IsSymm ∧ frameElliptic l C P ∧
        T = !![T 0 0, T 0 1; T 0 1, -T 0 0] ∧ higherV T = higherSurfaceV F S (X p) ∧
        (∀ i j, |higherRoot P i j| ≤ C) ∧ (∀ i j, |A i j| ≤ C * higherV T) := by
  obtain ⟨R,hR,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := higher_patch_entries_uniform hl hR
  exact ⟨C,hC,h hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
