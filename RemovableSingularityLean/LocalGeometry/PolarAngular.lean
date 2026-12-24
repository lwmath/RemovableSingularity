/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarFlow
public import RemovableSingularityLean.LocalGeometry.PolarJacobi
public import RemovableSingularityLean.LocalGeometry.PolarMetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Angular variation on the C² graph

§2. All angles share the same solution map. The scalar field,
its derivative and the transported transverse vector are constructed
simultaneously on each ray.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polar equations at a fixed angle, including the actual partial
derivatives and the parallel transport of the transverse unit vector. -/
@[expose] def IsGraphPolarRay (u : E → ℝ) (F W : ℝ × ℝ → E)
    (θ : ℝ) (I : Set ℝ) (j d : ℝ → ℝ) (N : ℝ → E) : Prop :=
  let z := fun t => (F (t, θ), W (t, θ))
  j 0 = 0 ∧ d 0 = 1 ∧
  (∀ t ∈ I, HasDerivAt j (d t) t) ∧
  (∀ t ∈ I, HasDerivAt d (-graphRayCurvature u z t * j t) t) ∧
  ∀ t ∈ I,
    let p := fderiv ℝ u (F (t, θ))
    HasDerivAt (fun s => F (s, θ)) (W (t, θ)) t ∧
    HasDerivAt (fun φ => F (t, φ)) (j t • N t) θ ∧
    HasDerivAt N (-(graphGamma u (z t)) (N t)) t ∧
    graphMetric p (W (t, θ)) (W (t, θ)) = 1 ∧
    graphMetric p (N t) (N t) = 1 ∧ graphMetric p (W (t, θ)) (N t) = 0

/-- A common polar family with the prescribed initial directions and the
scalar and vector equations, including the center. -/
theorem exists_graph_polar {U : Set E} {u : E → ℝ} {x a b : E}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hx : x ∈ U) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∃ (R : ℝ) (F W : ℝ × ℝ → E) (j d : ℝ → ℝ → ℝ) (N : ℝ → ℝ → E),
      let I := Ioo (-R) R
      0 < R ∧ ContDiffOn ℝ 1 F (I ×ˢ univ) ∧ ContDiffOn ℝ 1 W (I ×ˢ univ) ∧
      MapsTo F (I ×ˢ univ) U ∧
      ∀ θ : ℝ,
        let z := fun t => (F (t, θ), W (t, θ))
        z 0 = rayInitial u x a b θ ∧ IsIntegralCurveOn z (fun _ => graphSpray u) I ∧
        N θ 0 = graphBasis (fderiv ℝ u x) (rayTransverse a b θ) ∧
        IsGraphPolarRay u F W θ I (j θ) (d θ) (N θ) := by
  obtain ⟨R, Φ, hR, hΦ, h⟩ := exists_polar_flow hd ho hu hx ha hb hab
  let F := fun p => (Φ p).1
  let W := fun p => (Φ p).2
  have hex (θ : ℝ) : ∃ (j d : ℝ → ℝ) (N : ℝ → E),
      N 0 = graphBasis (fderiv ℝ u x) (rayTransverse a b θ) ∧
      IsGraphPolarRay u F W θ (Ioo (-R) R) j d N := by
    let z := fun t => Φ (t, θ)
    obtain ⟨h0, hz, hm, P, Z, hP, hZ, hD⟩ := h θ
    have hx0 : (z 0).1 = x := congrArg Prod.fst h0
    obtain ⟨hr, hn, hrn⟩ := ray_orthonormal ha hb hab θ
    obtain ⟨j, d, hj0, hd0, hj, hd', he⟩ := exists_graph_angular_jacobi
      hR ho hu hz hm hP hZ hr hn hrn (by rw [show Φ (0, θ) = _ from h0]; rfl)
    let n := rayTransverse a b θ
    have hpos (t : ℝ) (ht : t ∈ Icc (-R) R) :
        HasDerivWithinAt (fun s => (z s).1) (z t).2 (Icc (-R) R) t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
    refine ⟨j, d, fun t => P t n, ?_, hj0, hd0, fun t ht => hj t (Ioo_subset_Icc_self ht),
      fun t ht => hd' t (Ioo_subset_Icc_self ht), ?_⟩
    · simp only [hP.1, show (Φ (0, θ)).1 = x from hx0, n]
    intro t ht
    have hc := Ioo_subset_Icc_self ht
    obtain ⟨hv, hv'⟩ := he t hc
    rw [show (Φ (0, θ)).1 = x from hx0] at hv'
    have hi := hP.isometry ho hu hm hpos hc
    refine ⟨(hpos t hc).hasDerivAt (Icc_mem_nhds ht.1 ht.2), ?_, ?_, ?_, ?_, ?_⟩
    · exact ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt θ
        (hD t ht)).congr_deriv hv'
    · simpa only [ContinuousLinearMap.comp_apply, neg_apply, map_zero, add_zero] using
        (hP.2 t hc).clm_apply (hasDerivAt_const t n)
    · unfold F W
      rw [hv, hi, real_inner_self_eq_norm_sq, hr, one_pow]
    · unfold F
      rw [hi, real_inner_self_eq_norm_sq, show ‖n‖ = 1 from hn, one_pow]
    · unfold F W
      rw [hv, hi]
      exact hrn
  choose j d N hn hr using hex
  refine ⟨R, F, W, j, d, N, hR, hΦ.fst, hΦ.snd, ?_, fun θ =>
    ⟨(h θ).1, (h θ).2.1.mono Ioo_subset_Icc_self, hn θ, hr θ⟩⟩
  exact fun p hp => (h p.2).2.2.1 p.1 (Ioo_subset_Icc_self hp.1)

end RemovableSingularityLean.LocalGeometry
