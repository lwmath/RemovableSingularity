/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetGraph
public import RemovableSingularityLean.LocalGeometry.DTInterior

/-!
# Separation of two ordered solutions of the anisotropic graph equation

§2. The single interior constant controls the separation in
both directions, its first derivative and Hölder seminorm, and each
Sobolev term through order two. The classical derivatives are the weak
derivatives by `dt_norm_weak`. Either form of the graph equation suffices.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem dt_gap {l L M r p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hM : 0 < M) (hr : 0 < r) (hr' : r < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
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
      dt_solution F q n t i M u → dt_solution F q n t i M v →
      (∀ y ∈ ball 0 1, u y < v y) →
      let w := v - u
      dtNormBound w r p γ (C * w 0) ∧ ∀ x ∈ ball (0 : E) r, w 0 ≤ C * w x := by
  obtain ⟨R,hrR,hR⟩ := exists_between hr'
  obtain ⟨K,ν,hK,hν,hjet⟩ := dt_graph_coefficients hl hL hM hR
  obtain ⟨C,hC,hbound⟩ := dt_interior hr hrR hν hK hp hγ hγ'
  refine ⟨C,hC,?_⟩
  intro F hh hf hU hell q n t i u v ht ht' hn hi hu hv ho w
  let Z := fun y => (q + t • (i y + v y • n), n - i (gradient v y))
  let P := fun y => D (D (F (Z y).1)) (Z y).2
  let A := fun y => Matrix.of fun a b => P y (i (e a)) (i (e b))
  exact hbound (A := A) (v := w) ⟨fun y hy => sub_pos.mpr (ho y (ball_subset_ball hR.le hy)),
    hjet F hh hf hU hell q n t i u v ht ht' hn hi hu hv⟩

end RemovableSingularityLean.LocalGeometry
