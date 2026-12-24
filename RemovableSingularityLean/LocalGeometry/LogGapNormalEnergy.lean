/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergySign
public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal

/-!
# The geometric cutoff energy on all components

§2. Choose a regular local equation at the point
of evaluation and use its normal field throughout the differentiation.
The result agrees with every continuous choice of unit normal, so the
density remains defined where the comparison displacement is zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {U : Set Space} {y : Space} {f φ : Space → ℝ} {d : Space → Space}

open Classical in
/-- The right-hand integrand in the logarithmic gap estimate. The local
regular equation may be chosen separately at each point. -/
@[expose] noncomputable def gapGeometricEnergy (U : Set Space) (φ : Space → ℝ) (y : Space) : ℝ :=
  if h : ∃ f, defines_surface_at 2 f U y then
    gapCutoffEnergy U (gapLocalNormal h.choose) φ y
  else 0

/-- The geometric cutoff density is nonnegative, including on components
where the comparison displacement vanishes. -/
theorem gapGeometricEnergy_nonneg (U : Set Space) (φ : Space → ℝ) (y : Space) :
    0 ≤ gapGeometricEnergy U φ y := by
  unfold gapGeometricEnergy
  split
  · unfold gapCutoffEnergy
    positivity
  · exact le_rfl

/-- The geometric cutoff energy vanishes off the relative support. -/
theorem gapGeometricEnergy_eq_zero (hy : y ∈ U) (hφ : φ =ᶠ[𝓝[U] y] fun _ => 0) :
    gapGeometricEnergy U φ y = 0 := by
  have hz : φ y = 0 := hφ.self_of_nhdsWithin hy
  unfold gapGeometricEnergy
  split
  · simp [gapCutoffEnergy, gapTangentialGradient, gradientWithin,
      hφ.fderivWithin_eq_of_mem hy, hz]
  · rfl

private theorem gap_local_normal_prop (hf : defines_surface_at 2 f U y) :
    ∀ᶠ z in 𝓝[U] y, ‖gapLocalNormal f z‖ = 1 ∧ ∃ g, defines_surface_at 1 g U z ∧
      ∀ v, fderiv ℝ g z v = 0 → ⟪gapLocalNormal f z, v⟫ = 0 := by
  filter_upwards [(gap_local_normal_eventually hf).filter_mono nhdsWithin_le_nhds] with z hz
  obtain ⟨_, hn, hg, ho⟩ := hz
  exact ⟨hn, f, ⟨hg.1.of_le (by norm_num), hg.2⟩, fun v => (ho v).mp⟩

/-- Any regular local equation gives the same density. The equation may
be fixed on a chart when proving measurability and integrability. -/
theorem gapGeometricEnergy_eq_localNormal (hy : y ∈ U) (hf : defines_surface_at 2 f U y)
    (φ : Space → ℝ) :
    gapGeometricEnergy U φ y = gapCutoffEnergy U (gapLocalNormal f) φ y := by
  have h : ∃ g, defines_surface_at 2 g U y := ⟨f, hf⟩
  rw [gapGeometricEnergy, dite_eq_left h]
  obtain ⟨hc, hn, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  have hc' := (gap_local_normal_eventually h.choose_spec).self_of_nhds.1
  exact gapCutoffEnergy_congr_normal hy hf hn (fun v => (ho v).mp)
    (gap_normal_eventuallyEq_or_neg hy hc'.continuousAt.continuousWithinAt
      hc.continuousAt.continuousWithinAt (gap_local_normal_prop h.choose_spec)
      (gap_local_normal_prop hf)) φ

/-- On the positive locus one can evaluate the geometric energy in the
orientation towards the comparison sheet. Only continuity of the
normalized displacement and its local normal property are needed. -/
theorem gapGeometricEnergy_eq_cutoff (hU : embedded_surface U) (hy : y ∈ U)
    (hc : ContinuousWithinAt (NormedSpace.normalize ∘ d) U y)
    (hn : ∀ᶠ z in 𝓝[U] y, ‖NormedSpace.normalize (d z)‖ = 1 ∧
      ∃ g, defines_surface_at 1 g U z ∧
        ∀ v, fderiv ℝ g z v = 0 → ⟪NormedSpace.normalize (d z), v⟫ = 0)
    (φ : Space → ℝ) :
    gapGeometricEnergy U φ y = gapCutoffEnergy U d φ y := by
  obtain ⟨f, hf⟩ := hU y hy
  rw [gapGeometricEnergy_eq_localNormal hy hf φ]
  obtain ⟨hcf, hnf, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  have he : NormedSpace.normalize ∘ gapLocalNormal f =ᶠ[𝓝[U] y] gapLocalNormal f := by
    filter_upwards [gap_local_normal_prop hf] with z hz
    exact NormedSpace.normalize_eq_self_of_norm_eq_one hz.1
  have hsign := gap_normal_eventuallyEq_or_neg hy hc hcf.continuousAt.continuousWithinAt
    hn (gap_local_normal_prop hf)
  symm
  refine gapCutoffEnergy_congr_normalize hy hf ?_ ?_ ?_ φ
  · rwa [NormedSpace.normalize_eq_self_of_norm_eq_one hnf]
  · rw [NormedSpace.normalize_eq_self_of_norm_eq_one hnf]
    exact fun v => (ho v).mp
  · exact hsign.imp (fun h => h.trans he.symm) fun h => h.trans he.symm.neg

/-- Evaluation with an arbitrary continuous local unit normal, without
rescaling the field or requiring a global orientation. -/
theorem gapGeometricEnergy_eq_unitNormal (hU : embedded_surface U) (hy : y ∈ U)
    (hc : ContinuousWithinAt d U y)
    (hn : ∀ᶠ z in 𝓝[U] y, ‖d z‖ = 1 ∧ ∃ g, defines_surface_at 1 g U z ∧
      ∀ v, fderiv ℝ g z v = 0 → ⟪d z, v⟫ = 0) (φ : Space → ℝ) :
    gapGeometricEnergy U φ y = gapCutoffEnergy U d φ y := by
  obtain ⟨f, hf⟩ := hU y hy
  rw [gapGeometricEnergy_eq_localNormal hy hf φ]
  obtain ⟨hcf, hnf, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  exact (gapCutoffEnergy_congr_normal hy hf hnf (fun v => (ho v).mp)
    (gap_normal_eventuallyEq_or_neg hy hc hcf.continuousAt.continuousWithinAt hn
      (gap_local_normal_prop hf)) φ).symm

end RemovableSingularityLean.LocalGeometry
