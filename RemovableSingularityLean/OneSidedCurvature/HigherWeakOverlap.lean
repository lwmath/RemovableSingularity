/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherTransition
import RemovableSingularityLean.OneSidedCurvature.HigherOverlapProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Differentiating the centered tensor under a change of graph

§4. Pull back the weak partials from the second graph.
In the first graph the two changes of frame are C¹ coefficients.
A constant sign accounts for either choice of local unit normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Metric MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {S : Set E3} {A B : HigherFluxChart F S}
    {p : Plane} {Φ : Plane → Plane} {P : Plane → Mat} {ε r c M : ℝ}

local notation "W" => ball p r
local notation "K" => closedBall p r

theorem weak_tensor_overlap (hsub : K ⊆ ball 0 A.R)
    (hΦ : ∀ y ∈ W, ContDiffAt ℝ 1 Φ y) (hinj : InjOn Φ W) (hmap : MapsTo Φ W (ball 0 B.r))
    (hc : 0 < c) (hdet : ∀ y ∈ W, c ≤ |(D Φ y).det|) (hD : ∀ y ∈ W, ‖D Φ y‖ ≤ M)
    (hP : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ 1 (fun z => P z i j) y)
    (ht : ∀ y ∈ W, B.T (Φ y) = ε • (P y * A.T y * (P y).transpose)) :
    ∀ᵐ y ∂volume.restrict W, ∀ k, let dP := Matrix.of fun i j => D (fun z => P z i j) y (e k)
      (∑ l, (D Φ y (e k)) l • B.dT (Φ y) l) = ε •
        (dP * A.T y * (P y).transpose + P y * A.dT y k * (P y).transpose +
          P y * A.T y * dP.transpose) := by
  have : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hsub' := ball_subset_closedBall.trans hsub
  refine ae_all_iff.mpr fun k => ?_
  suffices hh : ∀ i j : Fin 2, ∀ᵐ y ∂volume.restrict W,
      (∑ l, (D Φ y (e k)) l * B.dT (Φ y) l i j) =
        (ε • ((Matrix.of fun a b => D (fun z => P z a b) y (e k)) * A.T y * (P y).transpose +
          P y * A.dT y k * (P y).transpose +
          P y * A.T y * (Matrix.of fun a b => D (fun z => P z a b) y (e k)).transpose) : Mat) i j by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hh i))] with y hy
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hy i j
  intro i j
  let u := fun (z : Fin 2 × Fin 2) x => A.T x z.1 z.2
  let g := fun (z : Fin 2 × Fin 2) x => A.dT x k z.1 z.2
  let a := fun (z : Fin 2 × Fin 2) x => ε * (P x i z.1 * P x j z.2)
  let d := fun y => ∑ l, (D Φ y (e k)) l * B.dT (Φ y) l i j
  obtain ⟨hd,hwd⟩ := higher_weak_transition (F := fun l y => B.dT y l i j)
    B.hr B.hrR (B.cont i j) (fun l => (B.weak l i j).1) (fun l => (B.weak l i j).2)
    hΦ hinj hmap hc hdet hD k
  have hg (z) : IntegrableOn (g z) W :=
    (((A.weak k z.1 z.2).1.mono_measure
      (Measure.restrict_mono_set _ hsub')).integrable (by norm_num))
  have ha (z) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (a z) x :=
    contDiffAt_const.mul ((hP x hx i z.1).mul (hP x hx j z.2))
  have hsum : ∀ᵐ x ∂volume.restrict W, d x = ∑ z, (g z x * a z x + u z x * D (a z) x (e k)) := by
    refine higher_overlap_sum (u := u) (g := g) (a := a) (e k) hsub'
      (fun z => (A.cont _ _).mono hsub) hg ha (fun z => (A.weak k z.1 z.2).2)
      (hd.integrable (by norm_num)) ?_
    intro φ hφ hk htφ
    refine (hwd φ hφ hk htφ).trans (congrArg Neg.neg ?_)
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    rw [ht y hy]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two, a, u]
    ring
  filter_upwards [hsum,ae_restrict_mem measurableSet_ball] with y hy hy'
  have h (m n) := (hP y (ball_subset_closedBall hy') m n).differentiableAt one_ne_zero
  have hdP (z : Fin 2 × Fin 2) : D (a z) y (e k) =
      ε * (D (fun x => P x i z.1) y (e k) * P y j z.2 +
        P y i z.1 * D (fun x => P x j z.2) y (e k)) := by
    change D (fun x => ε * ((fun x => P x i z.1) * (fun x => P x j z.2)) x) y (e k) = _
    rw [fderiv_const_mul ((h i z.1).mul (h j z.2)), fderiv_mul (h i z.1) (h j z.2)]
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show (∑ l, (D Φ y (e k)) l * B.dT (Φ y) l i j) = _ from hy]
  simp only [hdP, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, a, g, u]
  ring

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
