/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarRegular
public import RemovableSingularityLean.LocalGeometry.PolarRadius
public import RemovableSingularityLean.LocalGeometry.PolarInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# C² radius on every regular inverse branch

§2. The first-variation pairing comes from the two polar columns.
The inverse function theorem applies off the center wherever the angular
factor is nonzero, even past an earlier conjugate point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- Local inversion, the gradient formula and C² regularity. Only the rays
through parameters in the open set A need to be described. -/
theorem exists_graph_polar_inverse {U : Set E} {u : E → ℝ} {F W : ℝ × ℝ → E}
    {A : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hA : IsOpen A) (hf : ContDiffOn ℝ 1 F A) (hw : ContDiffOn ℝ 1 W A)
    (hm : MapsTo F A U)
    (hr : ∀ q ∈ A, ∃ (I : Set ℝ) (j d : ℝ → ℝ) (N : ℝ → E),
      q.1 ∈ I ∧ IsGraphPolarRay u F W q.2 I j d N)
    (hp : p ∈ A) (hi : Function.Injective (fderiv ℝ F p)) :
    ∃ (V : Set E) (G : E → ℝ × ℝ), IsOpen V ∧ F p ∈ V ∧ V ⊆ U ∧ MapsTo G V A ∧
      ContDiffOn ℝ 1 G V ∧ (∀ x ∈ V, F (G x) = x) ∧ G (F p) = p ∧
      (∀ᶠ q in 𝓝 p, G (F q) = q) ∧ ContDiffOn ℝ 2 (fun x => (G x).1) V ∧
      ∀ x ∈ V, ∀ v, fderiv ℝ (fun y => (G y).1) x v =
        graphMetric (fderiv ℝ u x) (W (G x)) v := by
  obtain ⟨V, G, hv, hx, hs, hG, hg, he, he', hi'⟩ :=
    exists_polar_inverse hd ho (hm hp) (hA.mem_nhds hp) (hf.contDiffAt (hA.mem_nhds hp)) hi
  have hF (x : E) (h : x ∈ V) : DifferentiableAt ℝ F (G x) :=
    (hf.contDiffAt (hA.mem_nhds (hG h))).differentiableAt one_ne_zero
  have hM (x : E) (h : x ∈ V) (v : ℝ × ℝ) :
      graphMetric (fderiv ℝ u x) (W (G x)) (fderiv ℝ F (G x) v) = v.1 := by
    obtain ⟨I, j, d, N, ht, hq⟩ := hr _ (hG h)
    conv => lhs; arg 1; rw [← he x h]
    exact hq.radial ht (hF x h) v
  exact ⟨V, G, hv, hx, hs, hG, hg, he, he', hi',
    contDiffOn_polarRadius ho hu hv hs hg he (fun _ h => hw.contDiffAt
      (hA.mem_nhds (hG h))) hF hM,
    fun _ h => fderiv_polarRadius_apply hv hg he hF hM h⟩

end RemovableSingularityLean.LocalGeometry
