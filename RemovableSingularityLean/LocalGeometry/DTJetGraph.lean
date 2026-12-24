/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetEquation
import RemovableSingularityLean.LocalGeometry.SLHessian
import RemovableSingularityLean.LocalGeometry.SLScale
import RemovableSingularityLean.LocalGeometry.SLJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform ellipticity and lower order bounds for the difference equation

§2. Choose the interior Hessian bound by the planar estimate of
graphbound before fixing either the integrand or the graph solutions.
The same matrix at the second solution serves for all the conclusions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- Interior estimates on the coefficients in the equation of two
graphs. The inputs impose no Hessian bound and allow either ordering. -/
theorem dt_graph_coefficients {l L M R : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hM : 0 < M) (hR : R < 1) :
    ∃ K ν : ℝ, 0 < K ∧ 0 < ν ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i M u → dt_solution F q n t i M v →
      let w := v - u
      let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
      let P := fun y => D (D (F (Z y).1)) (Z y).2
      let A := fun y => Matrix.of fun a b => P y (i (e a)) (i (e b))
      (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 w y) ∧
      (∀ y ∈ ball 0 R, ∀ a b, A y a b = A y b a ∧ |A y a b| ≤ K) ∧
      (∀ y ∈ ball 0 R, ∀ z : Plane, ν * ‖z‖ ^ 2 ≤ ∑ a, ∑ b, A y a b * z a * z b) ∧
      (∀ y ∈ ball 0 R, |∑ a, ∑ b, A y a b * D (D w) y (e a) (e b)| ≤
        K * (|w y| + ‖D w y‖)) ∧
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R, ∀ a b, |A y a b - A z a b| ≤ K * dist y z) := by
  obtain ⟨B, ν, hB, hν, hMB, hjet⟩ := slope_graphbound_coefficients hl hL hM
  obtain ⟨H, hH, hbound⟩ := slope_hessian hR hν hB
  let C := (3 * ((1 + (M + 1)) * L) * (1 + 4 * H))
  let K := max (B * (1 + H)) C
  have hBK : B * (1 + H) ≤ K := le_max_left _ _
  have hb : B ≤ K := (le_mul_of_one_le_right hB.le
    (le_add_of_nonneg_right hH.le)).trans hBK
  have hK := hB.trans_le hb
  refine ⟨K, ν, hK, hν, ?_⟩
  intro F hh hf hU hell q n t i u v ht ht' hn hi hu hv w Z P A
  have hT (f : Plane → ℝ) (h : dt_solution F q n t i M f) :
      ∀ y ∈ ball 0 R, ‖D (D f) y‖ ≤ H := by
    obtain ⟨ha, he, hal, hsize, hfl⟩ :=
      hjet F hh hf hU hell q n t 1 i f ht ht' hn hi h.1 h.2.1 h.2.2.1
    exact hbound _ _ f h.1 (fun y hy => (h.2.1 y hy).trans hMB) ha he hsize hal hfl
      (dt_equation hh hf hn hi h)
  obtain ⟨ha, he, hal, _, _⟩ :=
    hjet F hh hf hU hell q n t 1 i v ht ht' hn hi hv.1 hv.2.1 hv.2.2.1
  have hs : ball (0 : Plane) R ⊆ ball 0 1 := ball_subset_ball hR.le
  refine ⟨fun y hy => (hv.1 y (hs hy)).sub (hu.1 y (hs hy)),
    fun y hy a b => (ha y (hs hy) a b).imp_right (fun h => h.trans hb),
    fun y hy => he y (hs hy), ?_, ?_⟩
  · intro y hy
    obtain ⟨hsize, heq⟩ := dt_averaged_equation hM hL hH hh hf
      (fun x hx m hm => (hU x hx m hm).2) ht ht' hn hi hu hv (hs hy) (hT u hu y hy)
    let L' := dtAverage (dtResidual F q n t i y (D (D u) y)) (dtJet u y) (dtJet v y)
    change |∑ a, ∑ b, P y (i (e a)) (i (e b)) * D (D (v - u)) y (e a) (e b)| ≤ _
    rw [heq, ← Real.norm_eq_abs]
    exact (L'.le_of_opNorm_le (hsize.trans (le_max_right _ _)) (dtJet w y)).trans
      (mul_le_mul_of_nonneg_left (dt_jet_norm w y).2 hK.le)
  · intro y hy z hz a b
    exact (slope_lipschitz hB (fun x hx => hv.1 x (hs hx)) (hT v hv) hy hz
      (hal y (hs hy) z (hs hz) a b)).trans (mul_le_mul_of_nonneg_right hBK dist_nonneg)

end RemovableSingularityLean.LocalGeometry
