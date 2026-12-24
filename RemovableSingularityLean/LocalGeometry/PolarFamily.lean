/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarAngular
public import RemovableSingularityLean.LocalGeometry.PolarRestart
public import RemovableSingularityLean.LocalGeometry.PolarEvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Identification of angular variations on a whole segment

§2. Compare the covariant pair of the angle derivative with
the Jacobi solution on the whole interval in graph coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem exists_polar_ray_of_family {u : E → ℝ} {U : Set E} {A B : Set ℝ}
    {Φ : ℝ × ℝ → E × E} {T θ : ℝ} {x a b : E}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hA : IsOpen A) (hB : IsOpen B) (hΦ : ContDiffOn ℝ 1 Φ (A ×ˢ B))
    (h0 : ∀ φ ∈ B, Φ (0, φ) = rayInitial u x a b φ)
    (hz : ∀ φ ∈ B, IsIntegralCurveOn (fun s => Φ (s, φ)) (fun _ => graphSpray u) A)
    (hm : ∀ s ∈ A, ∀ φ ∈ B, (Φ (s, φ)).1 ∈ U)
    (hT : 0 < T) (hs : Icc 0 T ⊆ A) (hθ : θ ∈ B) :
    ∃ (j d : ℝ → ℝ) (N : ℝ → E),
      N 0 = graphBasis (fderiv ℝ u x) (rayTransverse a b θ) ∧
      IsGraphPolarRay u (fun p => (Φ p).1) (fun p => (Φ p).2) θ (Icc 0 T) j d N := by
  let z := fun s => Φ (s, θ)
  let n := graphBasis (fderiv ℝ u x) (rayTransverse a b θ)
  have he : z 0 = rayInitial u x a b θ := h0 θ hθ
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt z (graphSpray u (z t)) t :=
    (hz θ hθ t (hs ht)).hasDerivAt (hA.mem_nhds (hs ht))
  have hm' (t : ℝ) (ht : t ∈ Icc 0 T) : (z t).1 ∈ U := hm t (hs ht) θ hθ
  obtain ⟨hr, hn, hrn⟩ := ray_orthonormal ha hb hab θ
  have hi : graphMetric (fderiv ℝ u (z 0).1) (z 0).2 (z 0).2 = 1 ∧
      graphMetric (fderiv ℝ u (z 0).1) n n = 1 ∧
      graphMetric (fderiv ℝ u (z 0).1) (z 0).2 n = 0 := by
    simp only [he, n, rayInitial, graphMetric_graphBasis, real_inner_self_eq_norm_sq,
      hr, hn, hrn, one_pow, and_self]
  obtain ⟨j, d, N, hj0, hd0, hn0, hj, hd', hN⟩ :=
    exists_polar_transport hT ho hu hc hm' hi.1 hi.2.1 hi.2.2
  let V := fun t => polarCovariantPair u (z t) (deriv (fun φ => Φ (t, φ)) θ)
  have heq : EqOn V (fun t => (j t • N t, d t • N t)) (Icc 0 T) := by
    refine eqOn_polarSystem (z := z) hT.le ho hu
      (fun t ht => (hc t ht).continuousAt.continuousWithinAt) hm' ?_ ?_ ?_
    · exact fun t ht => hasDerivAt_polarCovariantPair hd ho hu hA hB hΦ hz hm
        (hs ht) hθ (hN t ht).2.1
    · exact fun t ht => hasDerivAt_polar_product (hj t ht) (hd' t ht)
        (hN t ht).1 (hN t ht).2.2.2
    · have hinit : HasDerivAt (fun φ => Φ (0, φ)) (0, n) θ :=
        (hasDerivAt_rayInitial u x a b θ).congr_of_eventuallyEq
          ((hB.eventually_mem hθ).mono h0)
      simp only [V, polarCovariantPair, hinit.deriv, map_zero, add_zero, hj0, hd0,
        zero_smul, one_smul, hn0]
  refine ⟨j, d, N, hn0, hj0, hd0, hj, hd', ?_⟩
  intro t ht
  have htθ : DifferentiableAt ℝ (fun φ => Φ (t, φ)) θ :=
    ((hΦ.contDiffAt ((hA.prod hB).mem_nhds (show (t, θ) ∈ A ×ˢ B from
      ⟨hs ht, hθ⟩))).differentiableAt one_ne_zero).comp θ
        (hasFDerivAt_prodMk_right t θ).differentiableAt
  exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hc t ht),
    ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt θ
      htθ.hasDerivAt).congr_deriv (congrArg Prod.fst (heq ht)), hN t ht⟩

end RemovableSingularityLean.LocalGeometry
