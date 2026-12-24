/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherChangeFrame
public import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# V is a scalar on the surface

§4. A change of frame preserves the restricted determinant.
Reversal of the normal preserves the fiber Hessian and negates the mixed
trace. The same scalar V therefore works on overlapping charts of either
orientation, even if the embedded surface is not orientable.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

variable {S : Set E3} {x n : E3} {e : Fin 2 → E3} {φ ν : Plane → E3}
variable {F : E3 → E3 → ℝ} {l : ℝ}

/-- Determinant of the fiber Hessian on the normal complement. -/
@[expose] noncomputable def higherFiberDet (g : E3 → ℝ) (n : E3) : ℝ :=
  if hn : ‖n‖ = 1 then (frameHessian g n (jo_patch_frame hn).choose).det else 0

theorem higherFiberDet_eq (g : E3 → ℝ) (hn : ‖n‖ = 1)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) :
    higherFiberDet g n = (frameHessian g n e).det := by
  rw [higherFiberDet, dite_eq_left hn]
  obtain ⟨hu,hv⟩ := (jo_patch_frame hn).choose_spec
  obtain ⟨hr,_,h⟩ := higher_hessian_change hn he ht hu hv g
  rw [h, higher_det_change hr]

/-- The nonnegative scalar recovered from the determinant of the centered matrix. -/
@[expose] noncomputable def higherSurfaceV (F : E3 → E3 → ℝ) (S : Set E3) (x : E3) : ℝ :=
  let n := gapBaseNormal S x x
  Real.sqrt (1 + mixedNormalTrace F x n ^ 2 / 4 - higherFiberDet (F x) n * massGauss S x)

private theorem higher_even_deriv {g : E3 → ℝ} (he : ∀ z, g (-z) = g z) (v : E3) :
    D g (-v) = -D g v := by
  have h := fderiv_comp_smul (f := g) (x := v) (-1 : ℝ)
  simp only [neg_one_smul, he] at h
  rw [h, neg_neg]

/-- Parity only requires homogeneity near the point in the base variable. -/
theorem higher_normal_reversal (hh : ∀ᶠ y in 𝓝 x, ∀ z : E3, F y (-z) = F y z)
    (n : E3) :
    D (D (F x)) (-n) = D (D (F x)) n ∧
    mixedNormalTrace F x (-n) = -mixedNormalTrace F x n := by
  constructor
  · have h := fderiv_comp_smul (f := D (F x)) (x := n) (-1 : ℝ)
    simp only [neg_one_smul, higher_even_deriv hh.self_of_nhds, fderiv_fun_neg] at h
    exact neg_injective h.symm
  · have hgrad : (fun y => gradient (F y) (-n)) =ᶠ[𝓝 x] fun y => -gradient (F y) n := by
      filter_upwards [hh] with y hy
      rw [gradient, gradient, higher_even_deriv hy, map_neg]
    have hD := hgrad.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_neg] at hD
    simp only [mixedNormalTrace, hD, neg_apply, inner_neg_right, Finset.sum_neg_distrib]

/-- Compute V using any normal chart and any orthonormal tangent frame. -/
theorem higherSurfaceV_frame (hs : embedded_surface S) (h : normal_chart S x n φ)
    (hx : x ∈ U) (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) :
    higherSurfaceV F S x = Real.sqrt (1 + mixedNormalTrace F x n ^ 2 / 4 -
      (frameHessian (F x) n e).det * massGauss S x) := by
  have hxS : x ∈ S := h.2.1 ▸ h.2.2.2.1.self_of_nhds
  obtain ⟨f,hf,hf'⟩ := exists_tangent_equation hs hxS
  have hperp (v : Plane) : ⟪gapBaseNormal S x x,D φ 0 v⟫ = 0 := by
    rw [hf']
    exact ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 _).mp
      ((h.tangent hf _).mpr ⟨v,rfl⟩)
  dsimp only [higherSurfaceV]
  rcases h.unit_normal_sign (norm_gapBaseNormal hs hxS) hperp with hn | hn
  · rw [hn, higherFiberDet_eq _ h.1 he ht]
  · have heven : ∀ᶠ y in 𝓝 x, ∀ z : E3, F y (-z) = F y z := by
      filter_upwards [isOpen_ball.eventually_mem hx] with y hy z
      simpa using hh y hy z (-1)
    obtain ⟨hP,hH⟩ := higher_normal_reversal heven n
    have ht' (i) : ⟪-n,e i⟫ = 0 := by rw [inner_neg_left, ht, neg_zero]
    rw [hn, hH, neg_sq, higherFiberDet_eq _ ((norm_neg n).trans h.1) he ht']
    simp only [frameHessian, hP]

/-- Every realization of the first row in a moving frame has the same length.
In particular no choice of global normal is needed. -/
theorem higherV_eq_surface (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (hs : embedded_surface S) (hstat : massStationary F S) (h : normal_chart S x n φ)
    (hx : x ∈ K) (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) (b : Frame) :
    let P := frameHessian (F x) n (D φ 0 ∘ b)
    higherV (higherTensor P (normalMatrix φ ν b) (mixedNormalTrace F x n)) = higherSurfaceV F S x := by
  intro P
  obtain ⟨_,_,_,_,hframe⟩ := higher_frame_bounds hl hb hh hf hell
  obtain ⟨_,_,_,_,_,_,hV,_⟩ := hframe hs hstat h hx hν hd ht b
  obtain ⟨he,hperp⟩ := higher_tangent_frame h b
  have hx' : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  rw [higherSurfaceV_frame hs h hx' hh he hperp, ← hV,
    Real.sqrt_sq (zero_le_one.trans (one_le_higherV _))]

/-- A common pair of constants for the scalar function on all stationary patches. -/
theorem higher_surface_bounds_uniform (hl : 0 < l) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
      ∀ {S : Set E3}, embedded_surface S → massStationary F S →
        ∀ x ∈ S, x ∈ K → 1 ≤ higherSurfaceV F S x ∧
          c * (1 + gapBaseCurvature S x) ≤ higherSurfaceV F S x ∧
          higherSurfaceV F S x ≤ C * (1 + gapBaseCurvature S x) := by
  obtain ⟨c,C,hc,hC,hframe⟩ := higher_frame_bounds_uniform hl hJ₀
  refine ⟨c,C,hc,hC,?_⟩
  intro F hb hh hf hell hjet S hs hstat x hx hx'
  obtain ⟨n,φ,ν,h,hν,hcν,_,ht⟩ := higher_normal_exists hs hx
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd := hcν.differentiableAt one_ne_zero
  obtain ⟨_,_,_,_,_,_,_,hlo,hup⟩ := hframe hb hh hf hell hjet hs hstat h hx' hν hd ht b
  rw [← higherV_eq_surface hl hb hh hf hell hs hstat h hx' hν hd ht b]
  exact ⟨one_le_higherV _, hlo, hup⟩

theorem higher_surface_bounds (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {S : Set E3}, embedded_surface S → massStationary F S →
        ∀ x ∈ S, x ∈ K → 1 ≤ higherSurfaceV F S x ∧
          c * (1 + gapBaseCurvature S x) ≤ higherSurfaceV F S x ∧
          higherSurfaceV F S x ≤ C * (1 + gapBaseCurvature S x) := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨c,C,hc,hC,h⟩ := higher_surface_bounds_uniform hl hJ₀
  exact ⟨c,C,hc,hC,h hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
