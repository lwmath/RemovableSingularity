/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarRegular
public import RemovableSingularityLean.LocalGeometry.PolarMeasure

/-!
# The signed angular factor as polar area density

§2. Work on one measurable injective patch. Regularity of each
positive subsegment is separate from injectivity of the patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


open MeasureTheory
open scoped ENNReal

/-- For differentiable heights this pulls back the weighted graph area
before the first conjugate point. The identity of densities uses only
`fderiv`. No global exclusion of the cut locus is used. -/
theorem lintegral_graph_area_eq_jacobi [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {F W : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} {J : ℝ × ℝ → ℝ}
    (hd : Module.finrank ℝ E = 2) (hD : MeasurableSet D) (hi : InjOn F D)
    (hr : ∀ q ∈ D, 0 < q.1 ∧ ∃ (I : Set ℝ) (d : ℝ → ℝ) (N : ℝ → E),
      Icc 0 q.1 ⊆ I ∧ IsGraphPolarRay u F W q.2 I (fun s => J (s, q.2)) d N)
    (hf : ∀ q ∈ D, ∀ s ∈ Ioc 0 q.1, DifferentiableAt ℝ F (s, q.2))
    (hreg : ∀ q ∈ D, ∀ s ∈ Ioc 0 q.1, Function.Injective (fderiv ℝ F (s, q.2)))
    (w : E → ℝ≥0∞) :
    (∫⁻ x in F '' D, w x * ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2))) =
      ∫⁻ q in D, w (F q) * ENNReal.ofReal (J q) := by
  rw [lintegral_graph_area_eq_polarDensity hd hD
    (fun q hq => hf q hq q.1 (right_mem_Ioc.mpr (hr q hq).1)) hi]
  apply setLIntegral_congr_fun hD
  intro q hq
  obtain ⟨ht, I, d, N, hs, h⟩ := hr q hq
  have he : polarDensity (fderiv ℝ u (F q)) (fderiv ℝ F q) = J q :=
    (h.density_before_singular ht hs (hf q hq) (hreg q hq)).2
  simp only [he]

end RemovableSingularityLean.LocalGeometry
