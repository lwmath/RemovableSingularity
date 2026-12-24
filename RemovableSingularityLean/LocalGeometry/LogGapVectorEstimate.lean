/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField

/-!
# Writing the estimate with the logarithmic vector field

§2. The smallness expression and both energies can be
written using the base equation alone. At a zero of the height the
component hypothesis makes its relative gradient vanish.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {U : Set Space} {d : Space → Space}
local notation "S" => gapPositive U d

/-- The intrinsic smallness expression at every point, and the
zero-extended squared logarithmic term for every cutoff. -/
theorem gap_field_identities
    (hn : ∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
      ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hd : ContinuousOn d U) {y : Space} (hy : y ∈ U) :
    (‖d y‖ * (1 + gapTangentialCurvature U d y) +
      ‖gapTangentialGradient U (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ =
      ‖d y‖ * (1 + gapBaseCurvature U y) + ‖gapBaseGradient U (fun z => ‖d z‖) y‖) ∧
    ∀ φ : Space → ℝ, (S).indicator (gapLogEnergy S d φ) y = φ y ^ 2 * ‖gapLogGradient U d y‖ ^ 2 := by
  have hU : embedded_surface U := fun p hp => (hn p hp).imp fun _ h => h.1
  let _ := locallyConnectedSpace_gap_surface hU
  by_cases hp : 0 < ‖d y‖
  · have hs : y ∈ S := ⟨hy, hp⟩
    have he (φ : Space → ℝ) : gapGeometricEnergy U φ y = gapCutoffEnergy U d φ y :=
      (gapGeometricEnergy_positive hn hcomp hd hs).trans (gapCutoffEnergy_gapPositive hcomp hs)
    obtain ⟨ha, hg⟩ := gap_base_norms hU hy he
    constructor
    · rw [ha, hg]
    · intro φ
      rw [indicator_of_mem hs, gapLogEnergy_gapPositive hcomp hs, gapLogGradient, ite_eq_left hp,
        hg, gapLogEnergy]
  · have hz := gap_height_zero_component hcomp hy hp
    have h0 : ‖d y‖ = 0 := hz.self_of_nhdsWithin hy
    constructor
    · simp [gapBaseGradient, gapTangentialGradient, gradientWithin, h0,
        hz.fderivWithin_eq_of_mem hy]
    · intro φ
      have hys : y ∉ S := fun h => hp h.2
      simp [indicator_of_notMem hys, gapLogGradient, hp]

/-- Recover the integral estimate in vector notation, keeping the
integrability of each side. -/
theorem gap_vector_estimate {φ : Space → ℝ} {C : ℝ}
    (hn : ∀ p ∈ U, ∃ f : Space → ℝ, defines_surface_at 2 f U p ∧
      ∀ v, fderiv ℝ f p v = 0 → ⟪d p, v⟫ = 0)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hd : ContinuousOn d U)
    (hE : IntegrableOn (gapGeometricEnergy U φ) U (surfaceMeasure Space) ∧
      IntegrableOn ((S).indicator (gapLogEnergy S d φ)) U (surfaceMeasure Space) ∧
      (∫ y in U, (S).indicator (gapLogEnergy S d φ) y ∂surfaceMeasure Space) ≤
        C * ∫ y in U, gapGeometricEnergy U φ y ∂surfaceMeasure Space) :
    let D := fun y => ‖gapBaseGradient U φ y‖ ^ 2 + (1 + gapBaseCurvature U y ^ 2) * φ y ^ 2
    let W := fun y => φ y ^ 2 * ‖gapLogGradient U d y‖ ^ 2
    IntegrableOn D U (surfaceMeasure Space) ∧ IntegrableOn W U (surfaceMeasure Space) ∧
      (∫ y in U, W y ∂surfaceMeasure Space) ≤ C * ∫ y in U, D y ∂surfaceMeasure Space := by
  intro D W
  have hU : embedded_surface U := fun p hp => (hn p hp).imp fun _ h => h.1
  have hm := measurableSet_gap_surface hU
  have hD : EqOn (gapGeometricEnergy U φ) D U := fun _ hy => gapGeometricEnergy_eq_base hU hy φ
  have hW : EqOn ((S).indicator (gapLogEnergy S d φ)) W U :=
    fun _ hy => (gap_field_identities hn hcomp hd hy).2 φ
  refine ⟨hE.1.congr_fun hD hm, hE.2.1.congr_fun hW hm, ?_⟩
  rw [← setIntegral_congr_fun hm hW, ← setIntegral_congr_fun hm hD]
  exact hE.2.2

end RemovableSingularityLean.LocalGeometry
