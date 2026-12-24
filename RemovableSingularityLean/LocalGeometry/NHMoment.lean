/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMomentLinear
public import RemovableSingularityLean.LocalGeometry.DTJetSolution
import RemovableSingularityLean.LocalGeometry.SLHessian
import RemovableSingularityLean.LocalGeometry.SLScale
import RemovableSingularityLean.LocalGeometry.SLJet
import Mathlib.Tactic.Positivity

/-!
# Uniform fixed translations of a graph Hessian

§2. The increment is measured in operator norm. Choose
the translation radius and moment constant before fixing the graph,
the integrand or the direction of translation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1

/-- Interior bound for the integer moments of Hessian differences,
uniform under translation by any vector in the smaller ball. -/
theorem nh_moment {l L r : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ r + d < 1 ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ N : E3, ‖N‖ = 1 →
        ‖D (Function.uncurry F) (x, N)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, N)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, N)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ N : E3, ‖N‖ = 1 → ∀ w, ⟪N, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) N w w) →
    ∀ (q N : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖N‖ = 1 → (∀ w, ⟪N, i w⟫ = 0) →
      dt_solution F q N t i (1 / 4) u →
      ∀ z : Plane, ‖z‖ ≤ d →
        (∫ x in ball 0 r, ‖D (D u) (x + z) - D (D u) x‖ ^ n) ≤ C * ‖z‖ ^ n := by
  obtain ⟨R, hrR, hR⟩ := exists_between hr'
  obtain ⟨B, ν, hB, hν, hMB, hjet⟩ :=
    slope_graphbound_coefficients hl hL (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨H, hH, hbound⟩ := slope_hessian hR hν hB
  let K := B * (1 + H) + H
  have hK : 0 < K := by unfold K; positivity
  have hBK : B * (1 + H) ≤ K := le_add_of_nonneg_right hH.le
  have hBK' : B ≤ K :=
    (le_mul_of_one_le_right hB.le (le_add_of_nonneg_right hH.le)).trans hBK
  have hHK : H ≤ K := le_add_of_nonneg_left (by positivity)
  obtain ⟨C, d, hC, hd, hrd, hlin⟩ := nh_moment_linear hr hrR hν hK n hn
  refine ⟨C, d, hC, hd, hrd.trans hR, ?_⟩
  intro F hh hf hU hell q N t i u ht ht' hN hi hu
  obtain ⟨ha, he, hal, hsize, hfl⟩ :=
    hjet F hh hf hU hell q N t 1 i u ht ht' hN hi hu.1 hu.2.1 hu.2.2.1
  have heq := dt_equation hh hf hN hi hu
  have hhess := hbound _ _ u hu.1 (fun y hy => (hu.2.1 y hy).trans hMB)
    ha he hsize hal hfl heq
  have hs : ball (0 : Plane) R ⊆ ball 0 1 := ball_subset_ball hR.le
  have hc := fun x hx => hu.1 x (hs hx)
  have hLip {x y : Plane} (hx : x ∈ ball (0 : Plane) R) (hy : y ∈ ball (0 : Plane) R)
      {b : ℝ} (hb : b ≤ B * (dist x y + ‖D u x - D u y‖)) :
      b ≤ K * dist x y :=
    (slope_lipschitz hB hc hhess hx hy hb).trans (mul_le_mul_of_nonneg_right hBK dist_nonneg)
  exact hlin _ _ u hc (fun x hx => (hhess x hx).trans hHK)
    (fun x hx i j => (ha x (hs hx) i j).imp_right (fun h => h.trans hBK'))
    (fun x hx => he x (hs hx))
    (fun x hx y hy i j => hLip hx hy (hal x (hs hx) y (hs hy) i j))
    (fun x hx y hy => hLip hx hy (hfl x (hs hx) y (hs hy)))
    (fun x hx => heq x (hs hx))

end RemovableSingularityLean.LocalGeometry
