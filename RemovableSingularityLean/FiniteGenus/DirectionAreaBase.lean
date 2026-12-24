/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaFrame
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField

/-!
# Geometric curvature in the area estimate

Identify the normal-graph expression in §3 with the geometric
curvature used in the logarithmic comparison. The normal selected from
a defining equation is held fixed during differentiation.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {S : Set E3} {G : E3 → E3 → ℝ} {U : E3 × E3 → ℝ}
    {ρ R r m M : ℝ}

local notation "W₀" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "Z" => (fun e : E3 => surface_critical S 0 R (fun y => U (y, e)))
local notation "Bᵤ" => (fun e : E3 => rim_critical S 0 R (fun y => U (y, e)))
local notation "Nᵤ" => (sphereDiskNormal U)

/-- The selected base normal can differ in sign from the moving normal.
The magnitude of the second fundamental form is the same in every frame. -/
theorem normal_chart.gapBaseCurvature_sq {x n : E3} {φ ν : Plane → E3}
    (h : normal_chart S x n φ) (hs : embedded_surface S)
    (hu : ‖ν 0‖ = 1) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ a in 𝓝 0, ∀ v, ⟪ν a, fderiv ℝ φ a v⟫ = 0) (b : Frame) :
    gapBaseCurvature S x ^ 2 = ∑ i, ∑ j, normalMatrix φ ν b i j ^ 2 := by
  have hx : x ∈ S := h.2.1 ▸ h.2.2.2.1.self_of_nhds
  rw [gapBaseCurvature, gapBaseNormal, dite_eq_left (hs x hx), gapTangentialCurvature,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [h.sum_normalMatrix_sq_of_equation hu hd ht (hs x hx).choose_spec b]
  simp only [gapTangentialShape_apply, gapLocalNormal, normalize_normalize, Function.comp_apply]
  rfl

/-- Every embedded surface carries this pointwise graph expression on
all its subsets, including noncompact windows. -/
theorem squared_curvature_on_gapBaseCurvature {T : Set E3}
    (hs : embedded_surface S) (ht : T ⊆ S) :
    squared_curvature_on S T (fun x => gapBaseCurvature S x ^ 2) := by
  intro x hx
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs (ht hx)
  obtain ⟨ν, hν, hd, hu, hp⟩ := h.oriented_normal hs
  exact ⟨n, φ, ν, h, hν, hd, hu, hp, h.gapBaseCurvature_sq hs hu.self_of_nhds
    (hd.differentiableAt one_ne_zero) hp⟩

/-- §3 with the intrinsic curvature on the actual punctured window. -/
theorem integrable_gapBaseCurvature_sq_of_area {ρU : ℝ} (hρU : R < ρU)
    (hs : embedded_surface S) (hp : proper_in S (ball 0 ρ \ {0}))
    (hρ : R < ρ) (hR : 0 < R) (hR1 : R < 1) (hreg : regular_radius S 0 R)
    (harea : μH[2] W₀ < ∞)
    (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → m ≤ G x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (hP : ∀ x ∈ W₀, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2)
    (hstat : stationary (N := E3) G S (ball 0 1 \ {0}))
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W₀, DifferentiableAt ℝ U (x, e))
    (hgrad : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρU, gradient (fun y => U (y, e)) x ≠ 0)
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρU, ContDiffAt ℝ 1 Nᵤ (x, e))
    (hr : r < 1)
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρU, directionError (Nᵤ ∘ Prod.mk x) e ≤ r)
    (g₀ : ℕ)
    (hcount : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * (Bᵤ e).ncard) :
    IntegrableOn (fun x => gapBaseCurvature S x ^ 2) W₀ μH[2] := by
  have hshape := squared_curvature_on_gapBaseCurvature (T := W₀) hs inter_subset_left
  exact integrable_squared_curvature_on_window_of_local_disks hρU hs hp hρ hR hR1 hreg harea
    (hshape.continuousOn hs) hshape hm hM hb hh hg hP hstat hu hgrad hN hr herr g₀ hcount

end RemovableSingularityLean.FiniteGenus
