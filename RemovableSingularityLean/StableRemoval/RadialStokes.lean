/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialStokesPoint
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Stokes estimate for the actual angular primitive

§7. Both cancellation and the integrable estimate apply
to the radial field itself. The constant depends only on the chosen
smooth covector, independently of the surface and of the last test.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)

theorem radial_stokes {B : Data → Cov} (hB : ContDiff ℝ ∞ B) :
    ∃ W : ℝ, ∀ {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → ContinuousOn N S →
      (∀ y ∈ S, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0) →
      (∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y) →
      (∃ K, LipschitzOnWith K f S) → HasCompactSupport (S.domRestrict f) →
      let Z := radialStokes S N e f B
      IntegrableOn Z S μ ∧ (∫ x in S, Z x ∂μ) = 0 ∧
        ∀ᵐ x ∂(μ).restrict S,
          |radialAngular S N e f (fluxAngularD B) x + Z x| ≤ W * radialCost S N f x := by
  obtain ⟨hB',M,hM,hb⟩ := radial_origin_bounds hB
  refine ⟨8*M,?_⟩
  intro S N e f hs hp hc hn he hγ hl hk Z
  let H := radialCovector N e B
  have h₀ : (0:E3) ∉ S := fun h => (hp.1 h).2 rfl
  have hH : ContDiffOn ℝ 1 H S := radial_covector_smooth hB hs h₀ hc hn he hγ
  have hz : Z = fun x => ‖x‖^2 * radialWedge S N e (fun y => f y^2 • H y) x := by
    have hu : (fun y => (f y^2 * radialSpeed N y^2) •
        B ((0,N y),fluxOrientedFrame (N y) (e y))) = fun y => f y^2 • H y := by
      funext y
      exact mul_smul _ _ _
    funext x
    unfold Z radialStokes
    rw [hu]
    rfl
  rw [hz]
  obtain ⟨hi,hzero⟩ := radial_wedge_lip hs hp hc hn he hH hl hk
  refine ⟨hi,hzero,?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),
    radial_lip_differentiable hs hc hn hl] with x hx hd
  rw [← radial_wedge_jet_eq hs hc hn he hH hx hd]
  exact radial_stokes_point hB' hM hb hs hc hn he hγ f hx (hp.1 hx).2

end RemovableSingularityLean.StableRemoval
