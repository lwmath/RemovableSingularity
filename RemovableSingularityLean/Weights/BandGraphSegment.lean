/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathInside
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Speed of the lifted straight segment on a normalized graph
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

theorem band_graph_segment (he : ‖e‖ = 1) (ha : 0 < a₀) (h : tubeWallUnit S x e a₀ j u)
    {r : ℝ} (hr : r ≤ 1) {p q : Plane} (hp : p ∈ ball (0:Plane) r)
    (hq : q ∈ ball (0:Plane) r) :
    let g := fun y => x + a₀ • (j y + u y • e)
    ∃ X : ℝ → E3, X 0 = g p ∧ X 1 = g q ∧ MapsTo X I (g '' ball 0 r) ∧
      DifferentiableOn ℝ X I ∧
      ∀ t ∈ I, ‖derivWithin X I t‖ ≤ 3*a₀*dist p q := by
  intro g
  let L : ℝ → Plane := lineMap p q
  have hm (t) (ht : t ∈ I) : L t ∈ ball (0:Plane) r := (convex_ball _ _).lineMap_mem hp hq ht
  have hb (t) (ht : t ∈ I) := ball_subset_ball hr (hm t ht)
  let X := g ∘ L
  let D := fun t => a₀ • (j (q-p) + fderiv ℝ u (L t) (q-p) • e)
  have hd (t) (ht : t ∈ I) : HasDerivAt X (D t) t := by
    have hl : HasDerivAt L (q-p) t := hasDerivAt_lineMap
    have hu := ((h.1 _ (hb t ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hl
    have hj := j.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hl
    exact (hasDerivAt_const_add_iff x).mpr ((hj.add (hu.smul_const e)).const_smul a₀)
  refine ⟨X,by simp [X,L],by simp [X,L],fun t ht => ⟨L t,hm t ht,rfl⟩,
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,?_⟩
  intro t ht
  rw [(hd t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  unfold D
  rw [norm_smul,Real.norm_of_nonneg ha.le,dist_comm p q,dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) ha.le).trans ?_
  rw [j.norm_map,norm_smul,he,mul_one]
  have hu := (ContinuousLinearMap.le_opNorm (fderiv ℝ u (L t)) (q-p)).trans
    (mul_le_mul_of_nonneg_right (h.2.1 _ (hb t ht)) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hu ha.le]


end RemovableSingularityLean.Weights
