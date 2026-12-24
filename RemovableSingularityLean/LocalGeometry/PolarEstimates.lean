/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarCurvature
public import RemovableSingularityLean.LocalGeometry.PolarRegular
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two applications of curvature comparison to graph data

§2. Only pointwise tangent bases are needed.
The radius from the stationary trace does not involve an absolute bound
on the shape. The normalized angular estimate uses a separate shape bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


variable {u : E → ℝ} {F W : ℝ × ℝ → E} {I : Set ℝ} {θ t : ℝ}
  {j d : ℝ → ℝ} {N : ℝ → E}

/-- The ceiling and radius depend only on the ellipticity constant and
the trace bound. For the stationary equation the trace equals minus H₀. -/
theorem exists_regular_polar_radius_of_trace {m : ℝ} (hm : 0 < m) (H : ℝ) :
    ∃ r > 0, ∀ {u : E → ℝ} {F W : ℝ × ℝ → E} {I : Set ℝ} {θ t : ℝ}
      {j d : ℝ → ℝ} {N : ℝ → E}, IsGraphPolarRay u F W θ I j d N →
      0 < t → t ≤ r → Icc 0 t ⊆ I → DifferentiableAt ℝ F (t, θ) →
      (∀ s ∈ Icc 0 t,
        let x := F (s, θ)
        ContDiffAt ℝ 2 u x ∧ ∃ (b : Module.Basis (Fin 2) ℝ E) (P : Matrix (Fin 2) (Fin 2) ℝ),
          (∀ i v, b.repr v i = graphMetric (fderiv ℝ u x) v (b i)) ∧ P 1 0 = P 0 1 ∧
          (∀ a c : ℝ, m * (a ^ 2 + c ^ 2) ≤
            P 0 0 * a ^ 2 + 2 * P 0 1 * a * c + P 1 1 * c ^ 2) ∧
          |(P * polarShapeMatrix u x b).trace| ≤ H) →
      0 < j t ∧ Function.Injective (fderiv ℝ F (t, θ)) ∧
        polarDensity (fderiv ℝ u (F (t, θ))) (fderiv ℝ F (t, θ)) = j t := by
  obtain ⟨r, hr, hc⟩ := exists_regular_polar_radius (E := E) (H ^ 2 / (4 * m ^ 2))
  refine ⟨r, hr, ?_⟩
  intro u F W I θ t j d N h ht htr hs hf hdata
  refine hc h ht htr hs hf ?_
  intro s hs'
  obtain ⟨hu, b, P, hb, hp, hell, htr'⟩ := hdata s hs'
  exact graphGauss_le_of_trace hu b hb P hm hp hell htr'

/-- In a tangent orthonormal basis the sum of squares is the squared
Hilbert–Schmidt norm of the second fundamental form. The determinant
estimate itself is valid in any basis. -/
theorem abs_graphGauss_le_half_sq {x : E} (b : Module.Basis (Fin 2) ℝ E) {M : ℝ}
    (h : ∑ i, ∑ k, polarShapeMatrix u x b i k ^ 2 ≤ M ^ 2) :
    |graphGauss (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x)| ≤ M ^ 2 / 2 := by
  let A := polarShapeMatrix u x b
  have he : graphGauss (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x) = A.det := by
    rw [show A = polarShapeMatrix u x b from rfl, polarShapeMatrix, LinearMap.det_toMatrix]
    rfl
  change ∑ i, ∑ k, A i k ^ 2 ≤ M ^ 2 at h
  simp only [Fin.sum_univ_two] at h
  rw [he, Matrix.det_fin_two, abs_le]
  constructor
  · linarith only [h, sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]
  · linarith only [h, sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

theorem IsGraphPolarRay.ratio_of_shape_bound (h : IsGraphPolarRay u F W θ I j d N)
    {M : ℝ} (ht : 0 < t) (hs : Icc 0 t ⊆ I)
    (ha : ∀ s ∈ Icc 0 t, ∃ b : Module.Basis (Fin 2) ℝ E,
      ∑ i, ∑ k, polarShapeMatrix u (F (s, θ)) b i k ^ 2 ≤ M ^ 2)
    (hsmall : M ^ 2 * t ^ 2 ≤ 1) : |j t / t - 1| ≤ M ^ 2 * t ^ 2 := by
  have hk (s : ℝ) (hs' : s ∈ Icc 0 t) :
      |graphRayCurvature u (fun a => (F (a, θ), W (a, θ))) s| ≤ M ^ 2 / 2 := by
    obtain ⟨b, hb⟩ := ha s hs'
    exact abs_graphGauss_le_half_sq b hb
  exact (h.ratio_bound ht hs hk (by linarith only [hsmall])).trans (le_of_eq (by ring))

end RemovableSingularityLean.LocalGeometry
