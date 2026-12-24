/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTGap
import Mathlib.Tactic.NormNum

/-!
# Both choices of the base sheet

§2. Reversing the ordering negates the vertical gap and
leaves all component estimates and seminorms unchanged.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

open MeasureTheory

theorem nh_neg {r p γ L : ℝ} {w : E → ℝ} (h : dtNormBound w r p γ L) :
    dtNormBound (-w) r p γ L := by
  obtain ⟨hb,hh,hm,hL,hg⟩ := h
  have he : D (-w) = - D w := funext fun x => fderiv_neg
  have he' : D (D (-w)) = - D (D w) := by
    rw [he]
    exact funext fun x => fderiv_neg
  refine ⟨?_,?_,hm.neg,by rwa [lpNorm_neg],?_⟩
  · intro x hx
    simpa only [he,Pi.neg_apply,abs_neg,norm_neg] using hb x hx
  · intro x hx y hy
    rw [he, Pi.neg_apply, Pi.neg_apply, ← neg_sub', norm_neg]
    exact hh x hx y hy
  intro i j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hg i j
  rw [he', he]
  simp only [Pi.neg_apply, neg_apply]
  exact ⟨h₁.neg, (lpNorm_neg _ _ _).trans_le h₂, h₃.neg, (lpNorm_neg _ _ _).trans_le h₄⟩

theorem nh_gap {l L r p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : E →ₗᵢ[ℝ] E3) (u v : E → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i (1/4) u → dt_solution F q n t i (1/4) v →
      ((∀ y ∈ ball 0 1, u y < v y) ∨ ∀ y ∈ ball 0 1, v y < u y) →
      let w := v - u
      dtNormBound w r p γ (C * |w 0|) ∧ ∀ x ∈ ball (0 : E) r, |w 0| ≤ C * |w x| := by
  obtain ⟨C,hC,h⟩ := dt_gap hl hL (by norm_num : (0 : ℝ) < 1/4) hr hr' hp hγ hγ'
  refine ⟨C,hC,?_⟩
  intro F hh hf hU hell q n t i u v ht ht' hn hi hu hv ho w
  have h₀ : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
  have hs : ball (0 : E) r ⊆ ball 0 1 := ball_subset_ball hr'.le
  rcases ho with hlt | hlt
  · rw [abs_of_pos (show 0 < w 0 from sub_pos.mpr (hlt 0 h₀))]
    obtain ⟨hb,hc⟩ := h F hh hf hU hell q n t i u v ht ht' hn hi hu hv hlt
    exact ⟨hb,fun x hx => (hc x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)⟩
  · obtain ⟨hb,hc⟩ := h F hh hf hU hell q n t i v u ht ht' hn hi hv hu hlt
    have he (x) (hx : x ∈ ball (0 : E) 1) : |w x| = (u-v) x :=
      (abs_sub_comm _ _).trans (abs_of_pos (sub_pos.mpr (hlt x hx)))
    rw [he 0 h₀]
    refine ⟨?_,fun x hx => by rw [he x (hs hx)]; exact hc x hx⟩
    simpa only [neg_sub, w] using nh_neg hb

end RemovableSingularityLean.LocalGeometry
