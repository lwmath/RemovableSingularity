/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphLocalFlow
public import RemovableSingularityLean.LocalGeometry.PolarDirection
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The family of all unit-speed rays from one point

§2. Compactness of the initial unit circle gives one time window
for all angles. The angle derivative below is taken in the family itself.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Phase" => E × E
local notation "Frame" => E →L[ℝ] E
local notation "Op" => (E × E) →L[ℝ] (E × E)

theorem exists_polar_flow {U : Set E} {u : E → ℝ} {x a b : E}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hx : x ∈ U) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∃ (R : ℝ) (F : ℝ × ℝ → Phase), 0 < R ∧
      ContDiffOn ℝ 1 F (Ioo (-R) R ×ˢ univ) ∧
      ∀ θ : ℝ,
        let z := fun t => F (t, θ)
        z 0 = rayInitial u x a b θ ∧
        IsIntegralCurveOn z (fun _ => graphSpray u) (Icc (-R) R) ∧
        (∀ t ∈ Icc (-R) R, (z t).1 ∈ U) ∧
        ∃ (P : ℝ → Frame) (Z : ℝ → Op), IsGraphParallel u z P R ∧
          IsGraphJacobi u z P Z R ∧
          ∀ t ∈ Ioo (-R) R, HasDerivAt (fun φ => F (t, φ))
            (graphVariation u z P Z t (0, graphBasis (fderiv ℝ u x) (rayTransverse a b θ))) θ := by
  let i := fun v : E => (x, graphBasis (fderiv ℝ u x) v)
  have hc : Continuous i := continuous_const.prodMk (graphBasis (fderiv ℝ u x)).continuous
  have hm : MapsTo Prod.fst (i '' Metric.sphere 0 1) U := by
    rintro _ ⟨v, _, rfl⟩
    exact hx
  obtain ⟨W, B, R, Ψ, hW, hsub, _, _, hBU, hR, h0, hz, hB, _, hF, hex, hD⟩ :=
    exists_local_graph_flow hd ho hu ((isCompact_sphere _ _).image hc) hm
  have hi (θ : ℝ) : rayInitial u x a b θ ∈ W :=
    hsub ⟨rayDirection a b θ, mem_sphere_zero_iff_norm.mpr (ray_orthonormal ha hb hab θ).1, rfl⟩
  refine ⟨R, fun p => Ψ p.1 (rayInitial u x a b p.2), hR, ?_, ?_⟩
  · exact hF.comp (contDiff_fst.prodMk
      ((contDiff_rayInitial u x a b).comp contDiff_snd)).contDiffOn
      (fun p hp => ⟨hp.1, hi p.2⟩)
  · intro θ
    obtain ⟨P, Z, hP, hZ⟩ := hex _ (hi θ)
    exact ⟨h0 _ (hi θ), hz _ (hi θ), fun _ ht => hBU (hB _ (hi θ) ht), P, Z, hP, hZ,
      fun t ht => (hD _ (hi θ) P Z hP hZ t ht).comp_hasDerivAt θ
        (hasDerivAt_rayInitial u x a b θ)⟩

end RemovableSingularityLean.LocalGeometry
