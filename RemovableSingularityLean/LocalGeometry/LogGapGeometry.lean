/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation estimates for the area vector

§2. In two dimensions the cofactor is affine
in height and the determinant is quadratic. Work with bounds on their
coefficients so the choice of a principal frame stays local to the point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace

variable {T W : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {i : T →ₗᵢ[ℝ] W} {D : T →L[ℝ] T} {a b c z ε : ℝ} {n : W}

/-- Uniform upper and lower bounds for the cofactor on the tangent plane. -/
theorem gap_cofactor_bounds (hD : ‖D‖ ≤ a) (hz : 0 ≤ z) (hza : z * a ≤ 1 / 2) (v : T) :
    ‖v‖ / 2 ≤ ‖v + z • D v‖ ∧ ‖v + z • D v‖ ≤ 2 * ‖v‖ := by
  have he : ‖z • D v‖ ≤ 1 / 2 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz]
    calc
      _ ≤ z * (‖D‖ * ‖v‖) := mul_le_mul_of_nonneg_left (D.le_opNorm v) hz
      _ = z * ‖D‖ * ‖v‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hD hz).trans hza) (norm_nonneg _)
  exact ⟨by linarith only [norm_sub_le_norm_add v (z • D v), he],
    by linarith only [norm_add_le v (z • D v), he, norm_nonneg v]⟩

/-- Proximity to the base unit normal and control of the height derivative
of the position and area vector together. -/
theorem gap_area_bounds (hn : ‖n‖ = 1) (i : T →ₗᵢ[ℝ] W)
    (hD : ‖D‖ ≤ a) (hb : |b| ≤ 2 * a) (hc : |c| ≤ a ^ 2)
    {ξ : T} (hz : 0 ≤ z) (hza : z * a ≤ ε) (hξ : ‖ξ‖ ≤ ε) (he : ε ≤ 1 / 10) :
    ‖(1 + z * b + z ^ 2 * c) • n - i (ξ + z • D ξ) - n‖ ≤ 5 * ε ∧
    ‖(n, (b + 2 * z * c) • n - i (D ξ))‖ ≤ 5 * (1 + a) := by
  have ha := (norm_nonneg _).trans hD
  have hza' : z * a ≤ 1 / 2 := by linarith
  have hdet : |z * b + z ^ 2 * c| ≤ 3 * ε := by
    calc
      _ ≤ |z * b| + |z ^ 2 * c| := abs_add_le _ _
      _ = z * |b| + z ^ 2 * |c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg (sq_nonneg z)]
      _ ≤ z * (2 * a) + z ^ 2 * a ^ 2 := by gcongr
      _ = 2 * (z * a) + (z * a) ^ 2 := by ring
      _ ≤ 3 * ε := by nlinarith only [hza, hza', mul_nonneg hz ha]
  constructor
  · rw [show (1 + z * b + z ^ 2 * c) • n - i (ξ + z • D ξ) - n =
        (z * b + z ^ 2 * c) • n - i (ξ + z • D ξ) by
          rw [add_assoc, add_smul, one_smul, add_sub_assoc, add_sub_cancel_left]]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, i.norm_map]
    linarith only [hdet, (gap_cofactor_bounds hD hz hza' ξ).2, hξ]
  · have hb' : |b + 2 * z * c| ≤ 3 * a := by
      calc
        _ ≤ |b| + |2 * z * c| := abs_add_le _ _
        _ = |b| + 2 * z * |c| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * z)]
        _ ≤ 2 * a + 2 * z * a ^ 2 := by gcongr
        _ ≤ 3 * a := by linarith only [mul_le_mul_of_nonneg_right hza' ha]
    rw [Prod.norm_mk, hn]
    refine max_le (by linarith only [ha]) ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, i.norm_map]
    have hDξ : ‖D ξ‖ ≤ a * 1 := (D.le_opNorm ξ).trans (by gcongr; linarith)
    linarith only [hb', hDξ, ha]

omit [InnerProductSpace ℝ W] in
/-- Every vector in the half-radius ball has norm in the scaling range. -/
theorem gap_norm_band (hn : ‖n‖ = 1) {q : W} (hq : ‖q - n‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 := by
  have h := norm_sub_norm_le n q
  rw [norm_sub_rev] at h
  constructor <;> linarith only [hn, hq, h, norm_sub_norm_le q n]

private theorem hessian_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} {L : ℝ} {p q : E}
    (hS : Convex ℝ S) (hp : p ∈ S) (hq : q ∈ S)
    (h : ∀ x ∈ S, ContDiffAt ℝ 3 f x ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ L) :
    ‖fderiv ℝ (fderiv ℝ f) q - fderiv ℝ (fderiv ℝ f) p‖ ≤ L * ‖q - p‖ := by
  refine hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f))
    ?_ ?_ hp hq
  case refine_2 =>
    intro x hx
    have hu := (h x hx).2
    rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at hu
    exact hu
  intro x hx
  have h₂ : ContDiffAt ℝ 2 (fderiv ℝ f) x := (h x hx).1.fderiv_right le_rfl
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := h₂.fderiv_right le_rfl
  exact h₁.differentiableAt one_ne_zero

/-- Freeze position and compare vertical Hessians along a normal segment.
The perturbation costs at most half the unit-normal ellipticity. -/
theorem gap_hessian_lower {G : W × W → ℝ} {x q : W} {L m : ℝ}
    (hn : ‖n‖ = 1) (hq : ‖q - n‖ ≤ 1 / 2) (hsmall : L * ‖q - n‖ ≤ m / 2)
    (hreg : ∀ r : W, 1 / 2 ≤ ‖r‖ → ‖r‖ ≤ 2 → ContDiffAt ℝ 3 G (x, r) ∧
      ‖iteratedFDeriv ℝ 3 G (x, r)‖ ≤ L)
    (hell : ∀ u : W, ⟪n, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (x, n) (0, u) (0, u))
    (u : W) (hu : ⟪n, u⟫ = 0) :
    m / 2 * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (x, q) (0, u) (0, u) := by
  let S := ({x} : Set W) ×ˢ closedBall n (1 / 2)
  let H := fderiv ℝ (fderiv ℝ G)
  have hS : Convex ℝ S := (convex_singleton x).prod (convex_closedBall n _)
  have hdiff := hessian_lipschitz (f := G) (L := L) hS
    (show (x, n) ∈ S from ⟨rfl, mem_closedBall_self (by norm_num)⟩)
    (show (x, q) ∈ S from ⟨rfl, by simpa only [mem_closedBall, dist_eq_norm] using hq⟩)
    (by
      rintro ⟨y, r⟩ hp
      have hy : y = x := hp.1
      subst y
      have hr : dist r n ≤ 1 / 2 := hp.2
      rw [dist_eq_norm] at hr
      obtain ⟨hl, hh⟩ := gap_norm_band hn hr
      exact hreg r hl hh)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub] at hdiff
  simp only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] at hdiff
  have hb := (H (x, q) - H (x, n)).le_opNorm₂ (0, u) (0, u)
  simp only [sub_apply, Real.norm_eq_abs, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at hb
  have he := (neg_le_abs _).trans hb
  have he' := mul_le_mul_of_nonneg_right (hdiff.trans hsmall) (sq_nonneg ‖u‖)
  unfold H at he
  linarith only [he, he', hell u hu]

end RemovableSingularityLean.LocalGeometry
