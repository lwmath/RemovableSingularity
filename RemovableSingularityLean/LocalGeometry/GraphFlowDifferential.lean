/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SprayJacobi
public import RemovableSingularityLean.LocalGeometry.SmoothSpatial


/-!
# Spatial differential of a smooth graph flow

§2. Apply the ODE derivative theorem to the Jacobi map itself.
The parallel and Jacobi initial conditions give the identity in coordinates.
The variational equation is proved by the graph curvature calculation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


variable {u : E → ℝ} {T : ℝ} {Φ : ℝ → (E × E) → E × E} {U : Set (E × E)}
  {x : E × E} {P : ℝ → E →L[ℝ] E} {Z : ℝ → (E × E) →L[ℝ] (E × E)}
local notation "I" => Icc (-T) T

/-- The spatial differential is the Jacobi map for any solutions of the
specified parallel-frame and Jacobi systems, including at the endpoints. -/
theorem hasFDerivAt_graphVariation (hd : Module.finrank ℝ E = 2)
    (hu : ContDiff ℝ ∞ u) (ho : IsOpen U) (hx : x ∈ U)
    (h0 : ∀ y ∈ U, Φ 0 y = y)
    (hz : ∀ y ∈ U, IsIntegralCurveOn (fun s => Φ s y) (fun _ => graphSpray u) I)
    (hp : IsGraphParallel u (fun s => Φ s x) P T)
    (hj : IsGraphJacobi u (fun s => Φ s x) P Z T)
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (Φ t) (graphVariation u (fun s => Φ s x) P Z t) x := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have hi : graphVariation u (fun s => Φ s x) P Z 0 = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [graphVariation, ContinuousLinearMap.comp_apply, hj.1, graphToFrame, graphFromFrame, hp.1]
    exact graphFrameOut_in (graphMetric_graphBasis _) _ w
  exact hasFDerivAt_ode_of_variation hT ho hx (contDiff_graphSpray hu) h0 hz hi
    (fun w _ hs => hasDerivWithinAt_graphVariation hd hu (hz x hx) hp hj w hs) ht

/-- A common bound for the differentials follows from the graph data, with no
bound on the third derivative and no lower bound on the speed. -/
theorem graphFlow_derivative_bound (hd : Module.finrank ℝ E = 2)
    (hu : ContDiff ℝ ∞ u) (ho : IsOpen U) (hx : x ∈ U)
    (h0 : ∀ y ∈ U, Φ 0 y = y)
    (hz : ∀ y ∈ U, IsIntegralCurveOn (fun s => Φ s y) (fun _ => graphSpray u) I)
    {C : ℝ} {K L : Set E} (hC : 1 ≤ C) (hB : GraphBounds C K L u)
    (hm : MapsTo (fun s => Φ s x) I (K ×ˢ L)) {t : ℝ} (ht : t ∈ I) :
    ‖fderiv ℝ (Φ t) x‖ ≤ C * (C * Real.exp (C * T)) := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have h₂ : ContDiffOn ℝ 2 u univ := (hu.of_le (by simp)).contDiffOn
  obtain ⟨P, Z, hp, hj, _⟩ :=
    exists_graph_variation isOpen_univ h₂ hT (hz x hx) (fun _ _ => mem_univ _)
  rw [(hasFDerivAt_graphVariation hd hu ho hx h0 hz hp hj ht).fderiv]
  have hnorm (s : ℝ) (hs : s ∈ I) : ‖P s‖ ≤ 1 :=
    norm_graphFrame_le_one (hp.isometry isOpen_univ h₂ (fun _ _ => mem_univ _)
      (fun r hr => (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt r
        (hz x hx r hr)) hs)
  exact (graph_variation_bounds hC hB hm hnorm hj ht).2.2.2.2

end RemovableSingularityLean.LocalGeometry
