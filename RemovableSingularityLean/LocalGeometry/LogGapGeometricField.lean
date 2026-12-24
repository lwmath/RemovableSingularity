/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricComponents

/-!
# The geometric fields in the logarithmic comparison

§2. Use a regular base equation to define the norm of the
second fundamental form and the projected gradient, even on a component
where the displacement vanishes. The logarithmic vector itself is zero
on every such component.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- A pointwise choice of base normal. Smoothness across different
choices is not required. The selected defining function is held fixed
when computing the curvature at each point. -/
@[expose] noncomputable def gapBaseNormal (U : Set Space) (y : Space) : Space → Space := by
  classical
  exact if h : ∃ f, defines_surface_at 2 f U y then gapLocalNormal h.choose else 0

/-- Hilbert–Schmidt curvature obtained from the regular base equation. -/
@[expose] noncomputable def gapBaseCurvature (U : Set Space) (y : Space) : ℝ :=
  gapTangentialCurvature U (gapBaseNormal U y) y

/-- Gradient tangent to the base surface, with no displacement required. -/
@[expose] noncomputable def gapBaseGradient (U : Set Space) (φ : Space → ℝ) (y : Space) : Space :=
  gapTangentialGradient U (NormedSpace.normalize (gapBaseNormal U y y)) φ y

/-- The logarithmic field with the zero extension of §2. -/
@[expose] noncomputable def gapLogGradient (U : Set Space) (d : Space → Space) (y : Space) : Space :=
  if 0 < ‖d y‖ then gapBaseGradient U (fun z => Real.log ‖d z‖) y else 0

variable {U : Set Space} {y : Space} {d : Space → Space}

/-- Full right-hand density computed on the base, including zero components. -/
theorem gapGeometricEnergy_eq_base (hU : embedded_surface U) (hy : y ∈ U) (φ : Space → ℝ) :
    gapGeometricEnergy U φ y = ‖gapBaseGradient U φ y‖ ^ 2 +
      (1 + gapBaseCurvature U y ^ 2) * φ y ^ 2 := by
  rw [gapGeometricEnergy, dite_eq_left (hU y hy), gapBaseGradient, gapBaseCurvature,
    gapBaseNormal, dite_eq_left (hU y hy)]
  rfl

/-- Equality of the two squared curvature norms and all squared gradient
norms follows by first applying the common density to the constant test. -/
theorem gap_base_norms (hU : embedded_surface U) (hy : y ∈ U)
    (he : ∀ φ : Space → ℝ, gapGeometricEnergy U φ y = gapCutoffEnergy U d φ y) :
    gapBaseCurvature U y = gapTangentialCurvature U d y ∧
    ∀ φ : Space → ℝ, ‖gapBaseGradient U φ y‖ =
      ‖gapTangentialGradient U (NormedSpace.normalize (d y)) φ y‖ := by
  have hc : gapBaseCurvature U y = gapTangentialCurvature U d y := by
    have H := (gapGeometricEnergy_eq_base hU hy (fun _ => 1)).symm.trans (he (fun _ => 1))
    have hz (n : Space) : gapTangentialGradient U n (fun _ => 1) y = 0 := by
      simp [gapTangentialGradient, gradientWithin]
    simp only [gapBaseGradient, gapCutoffEnergy, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
      one_pow, mul_one, zero_add, add_right_inj] at H
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp H
  refine ⟨hc, fun φ => ?_⟩
  have H := (gapGeometricEnergy_eq_base hU hy φ).symm.trans (he φ)
  rw [hc, gapCutoffEnergy, add_left_inj] at H
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

/-- For a zero component, all relative derivatives of the height are
zero near each of its points. -/
theorem gap_height_zero_component [LocallyConnectedSpace U]
    (hcomp : ∀ x : U, (∀ z ∈ connectedComponent x, ‖d z‖ = 0) ∨
      ∀ z ∈ connectedComponent x, 0 < ‖d z‖)
    (hy : y ∈ U) (hz : ¬ 0 < ‖d y‖) :
    (fun z => ‖d z‖) =ᶠ[𝓝[U] y] fun _ => 0 := by
  let V := (Subtype.val : U → Space) ⁻¹' gapPositive U d
  have hv : IsOpen Vᶜ := (isClopen_gapPositive hcomp).isClosed.isOpen_compl
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp hv
  have hyo : y ∈ O := by
    change (⟨y, hy⟩ : U) ∈ (Subtype.val : U → Space) ⁻¹' O
    rw [he]
    exact fun h => hz h.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hyo)] with z hu hzo
  have hnot : (⟨z, hu⟩ : U) ∈ Vᶜ := by rw [← he]; exact hzo
  exact le_antisymm (not_lt.mp fun h => hnot ⟨hu, h⟩) (norm_nonneg _)

end RemovableSingularityLean.LocalGeometry
