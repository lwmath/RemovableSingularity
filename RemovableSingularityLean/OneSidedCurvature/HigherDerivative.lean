/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMovingFrame
public import RemovableSingularityLean.OneSidedCurvature.HigherCoefficientUniform
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First derivatives of B and H₀ in a normal chart

§4. The chart differential at the origin is isometric and
the moving orthonormal frame has no tangential rotation there. Thus the
ordinary derivatives of the entries at the origin are the derivatives
in a frame parallel at that point. The estimate uses no derivative of
the second fundamental form.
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

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3}

/-- Control the derivative of the simultaneous position, normal and frame. -/
theorem higher_patch_speed (hs : embedded_surface S) (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hc : ContDiffAt ℝ 1 ν 0)
    (hu : ∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y,D φ y v⟫ = 0)
    (b : Frame) :
    let E := higherMovingFrame n (D φ 0 ∘ b) ν
    let X := fun y => ((φ y,ν y),E y)
    ContDiffAt ℝ 1 X 0 ∧ ‖D X 0‖ ≤ 1 + gapBaseCurvature S x := by
  intro E X
  obtain ⟨he,hperp⟩ := higher_tangent_frame h b
  obtain ⟨hE,hE'⟩ := higherMovingFrame_deriv h.1 hperp hν hc
  have hφ : ContDiffAt ℝ 1 φ 0 := h.2.2.1.of_le (by decide)
  refine ⟨(hφ.prodMk hc).prodMk hE, ?_⟩
  have hd := hc.differentiableAt one_ne_zero
  have hX : D X 0 = ((D φ 0).prod (D ν 0)).prod (D E 0) :=
    (((hφ.differentiableAt one_ne_zero).hasFDerivAt.prodMk hd.hasFDerivAt).prodMk
      (hE.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hk : 0 ≤ gapBaseCurvature S x := Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hn := (higher_normal_deriv_le hs h hν hd hu ht v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg v))
  rw [hX]
  change ‖((D φ 0 v,D ν 0 v),D E 0 v)‖ ≤ _
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  refine ⟨⟨?_,hn⟩, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  · obtain ⟨i,hi,_⟩ := h.2.2.2.2.2.1
    rw [hi, i.norm_map]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hk)
  · intro j
    change ‖D E 0 v j‖ ≤ _
    have heq : D E 0 v j = -⟪D ν 0 v,(D φ 0 ∘ b) j⟫ • n := hE' v j
    rw [heq, norm_smul, h.1, mul_one, Real.norm_eq_abs, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he.1 j, mul_one]
    exact hn

private theorem higher_components_le {Y : Plane → (Fin 2 → Fin 2 → ℝ) × ℝ}
    (hc : ContDiffAt ℝ 1 Y 0) :
    ContDiffAt ℝ 1 (fun y => (Y y).2) 0 ∧ ∀ i j,
      ContDiffAt ℝ 1 (fun y => (Y y).1 i j) 0 ∧
      ‖D (fun y => (Y y).1 i j) 0‖ + ‖D (fun y => (Y y).2) 0‖ ≤ 2 * ‖D Y 0‖ := by
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨hc.snd, fun i j => ⟨contDiffAt_pi.mp (contDiffAt_pi.mp hc.fst i) j,?_⟩⟩
  have hB := hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hd.fst i) j
  rw [hB.fderiv, hd.snd.fderiv, two_mul]
  apply add_le_add
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖(D Y 0 v).1 i j‖ ≤ _
    have h := (D Y 0).le_opNorm v
    rw [Prod.norm_def, max_le_iff] at h
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h.1)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have h := (D Y 0).le_opNorm v
    rw [Prod.norm_def, max_le_iff] at h
    exact h.2

/-- Each component of the derivative of B and the derivative of H₀ have
operator norm bounded by a common multiple of V at the center. -/
theorem higher_derivative_bounds_uniform {l : ℝ} (hl : 0 < l)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F R →
    ∀ {S : Set E3} {x n : E3} {φ ν : Plane → E3}, embedded_surface S →
      massStationary F S → normal_chart S x n φ → x ∈ K →
      ν 0 = n → ContDiffAt ℝ 1 ν 0 → (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) →
      (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) → ∀ b : Frame,
        let e := D φ 0 ∘ b
        let E := higherMovingFrame n e ν
        let H := fun y => mixedNormalTrace F (φ y) (ν y)
        let B := fun y => higherRoot (frameHessian (F (φ y)) (ν y) (E y))
        let T := higherTensor (frameHessian (F x) n e) (normalMatrix φ ν b) (mixedNormalTrace F x n)
        ContDiffAt ℝ 1 H 0 ∧ ∀ i j, ContDiffAt ℝ 1 (fun y => B y i j) 0 ∧
          ‖D (fun y => B y i j) 0‖ + ‖D H 0‖ ≤ C * higherV T := by
  obtain ⟨L,hL,hcoef⟩ := higher_coefficient_bound_uniform hl hR
  obtain ⟨c,_,hc,_,hframe⟩ := higher_frame_bounds_uniform hl hR
  refine ⟨2 * L / c, by positivity, ?_⟩
  intro F hb hh hf hell hjoint
    S x n φ ν hs hstat h hx hν hcν hu ht b e E H B T
  have hx' : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  have hg := hf x hx' n (norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero))
  obtain ⟨he,hperp⟩ := higher_tangent_frame h b
  have he₀ : E 0 = e := higherMovingFrame_center hperp hν
  let X := fun y => ((φ y,ν y),E y)
  have heq : X 0 = ((x,n),e) := by
    unfold X
    rw [h.2.1, hν, he₀]
  obtain ⟨hX,hX'⟩ := higher_patch_speed hs h hν hcν hu ht b
  have hC : ContDiffAt ℝ 1 (higherCoefficients F) (X 0) := by
    rw [heq]
    exact higher_coefficients_smooth hl hg (hell x hx' n h.1) he hperp
  have hC' : ‖D (higherCoefficients F) (X 0)‖ ≤ L := by
    rw [heq]
    exact hcoef hf hell hjoint x hx n h.1 e he hperp
  let Y := higherCoefficients F ∘ X
  have hY : ContDiffAt ℝ 1 Y 0 := hC.comp 0 hX
  have hY' : ‖D Y 0‖ ≤ L * (1 + gapBaseCurvature S x) := by
    unfold Y
    rw [fderiv_comp _ (hC.differentiableAt one_ne_zero) (hX.differentiableAt one_ne_zero)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hC' hX' (norm_nonneg _) hL.le)
  obtain ⟨_,_,_,_,_,_,_,hV,_⟩ := hframe hb hh hf hell hjoint hs hstat h hx hν (hcν.differentiableAt one_ne_zero) ht b
  have hV' : 1 + gapBaseCurvature S x ≤ higherV T / c := (le_div_iff₀' hc).mpr hV
  obtain ⟨hH,hB⟩ := higher_components_le hY
  refine ⟨hH,fun i j => ⟨(hB i j).1, (hB i j).2.trans ?_⟩⟩
  calc
    _ ≤ 2 * (L * (higherV T / c)) := mul_le_mul_of_nonneg_left
      (hY'.trans (mul_le_mul_of_nonneg_left hV' hL.le)) (by norm_num)
    _ = _ := by ring

/-- Specialization to one integrand by compactness. -/
theorem higher_derivative_bounds {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {S : Set E3} {x n : E3} {φ ν : Plane → E3}, embedded_surface S →
      massStationary F S → normal_chart S x n φ → x ∈ K →
      ν 0 = n → ContDiffAt ℝ 1 ν 0 → (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) →
      (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) → ∀ b : Frame,
        let e := D φ 0 ∘ b
        let E := higherMovingFrame n e ν
        let H := fun y => mixedNormalTrace F (φ y) (ν y)
        let B := fun y => higherRoot (frameHessian (F (φ y)) (ν y) (E y))
        let T := higherTensor (frameHessian (F x) n e) (normalMatrix φ ν b) (mixedNormalTrace F x n)
        ContDiffAt ℝ 1 H 0 ∧ ∀ i j, ContDiffAt ℝ 1 (fun y => B y i j) 0 ∧
          ‖D (fun y => B y i j) 0‖ + ‖D H 0‖ ≤ C * higherV T := by
  obtain ⟨R,hR,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := higher_derivative_bounds_uniform hl hR
  exact ⟨C,hC,h hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
