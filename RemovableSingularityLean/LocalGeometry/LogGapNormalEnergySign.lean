/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceEnergy
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceChart
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Independence of the normal in the cutoff energy

§2. Relative derivatives need not be unique in the normal
direction. A chart shows that the projected directions belong to the
tangent cone, where any two relative derivatives agree. Reversing the
normal thus only changes the sign of the projected shape operator.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter NormedSpace
open scoped Topology RealInnerProductSpace InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S : Set Space} {y : Space} {F : Space → ℝ} {d n m : Space → Space}

/-- At a regular surface point the tangent cone equals the plane
orthogonal to any unit normal. -/
theorem gap_tangentConeAt_eq (hy : y ∈ S) (hF : defines_surface_at 2 F S y)
    {u : Space} (hu : ‖u‖ = 1) (ho : ∀ v, fderiv ℝ F y v = 0 → ⟪u, v⟫ = 0) :
    tangentConeAt ℝ S y = ↑(ℝ ∙ u)ᗮ := by
  have hd := ((contMDiffAt_iff_contDiffAt.mp hF.1).differentiableAt (by decide)).hasFDerivAt
  have he : F =ᶠ[𝓝[S] y] Function.const Space (0 : ℝ) := by
    filter_upwards [hF.2.2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzS
    exact hz.mp hzS
  have hz : HasFDerivWithinAt F (0 : Space →L[ℝ] ℝ) S y :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).hasFDerivWithinAt.congr_of_eventuallyEq
      he (he.self_of_nhdsWithin hy)
  refine Subset.antisymm (fun v hv => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (ho v (hd.hasFDerivWithinAt.unique_on hz hv))) ?_
  obtain ⟨X, s, _, hs, h₀, hx, hX, _, hS, hreg, _, _⟩ := exists_gap_surface_chart hF hy
  subst y
  have hD := ((hX.contDiffAt (hs.mem_nhds h₀)).differentiableAt (by decide)).hasFDerivAt
  have ht : (fderiv ℝ X 0).range ≤ (ℝ ∙ u)ᗮ := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho _ ?_)
    have H := hz.comp_hasFDerivAt 0 hD ((hs.eventually_mem h₀).mono fun _ hv => hS hv)
    exact DFunLike.congr_fun ((hd.comp 0 hD).unique H) v
  have ht' : (fderiv ℝ X 0).range = (ℝ ∙ u)ᗮ := by
    let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    exact Submodule.eq_of_le_of_finrank_eq ht
      ((LinearMap.finrank_range_of_inj (f := (fderiv ℝ X 0).toLinearMap) (hreg 0 h₀)).trans
        (finrank_euclideanSpace_fin.trans
          (Submodule.finrank_orthogonal_span_singleton hu').symm))
  rw [← ht']
  rintro _ ⟨v, rfl⟩
  apply tangentConeAt_mono hS.image_subset
  exact (hD.hasFDerivWithinAt (s := s)).mapsTo_tangent_cone
    (by rw [tangentConeAt_of_mem_nhds (hs.mem_nhds h₀)]; exact mem_univ v)

private theorem gap_fderivWithin_neg {v : Space} (hv : v ∈ tangentConeAt ℝ S y)
    (n : Space → Space) : fderivWithin ℝ (-n) S y v = -fderivWithin ℝ n S y v := by
  by_cases hn : DifferentiableWithinAt ℝ n S y
  · exact hn.neg.hasFDerivWithinAt.unique_on hn.hasFDerivWithinAt.neg hv
  · rw [fderivWithin_zero_of_not_differentiableWithinAt hn,
      fderivWithin_zero_of_not_differentiableWithinAt (mt differentiableWithinAt_neg_iff.mp hn)]
    simp

/-- Reversing the normalized field changes the sign of the projected
shape operator. Only the normal at the base point has to be specified. -/
theorem gapTangentialShape_eq_neg (hy : y ∈ S) (hF : defines_surface_at 2 F S y)
    (hn : ‖normalize (n y)‖ = 1)
    (ho : ∀ v, fderiv ℝ F y v = 0 → ⟪normalize (n y), v⟫ = 0)
    (he : NormedSpace.normalize ∘ d =ᶠ[𝓝[S] y] -(NormedSpace.normalize ∘ n)) :
    gapTangentialShape S d y = -gapTangentialShape S n y := by
  have he' : normalize (d y) = -normalize (n y) := he.self_of_nhdsWithin hy
  apply ContinuousLinearMap.ext
  intro v
  have hv : v - ⟪normalize (n y), v⟫ • normalize (n y) ∈ tangentConeAt ℝ S y := by
    rw [gap_tangentConeAt_eq hy hF hn ho, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  simp only [neg_apply, gapTangentialShape_apply, he', inner_neg_left,
    neg_smul, smul_neg, neg_neg]
  exact (DFunLike.congr_fun (he.fderivWithin_eq_of_mem (𝕜 := ℝ) hy) _).trans
    (gap_fderivWithin_neg hv _)

/-- The Hilbert–Schmidt curvature is independent of the chosen local
orientation, and of any scaling absorbed by normalization. -/
theorem gapTangentialCurvature_congr_normalize (hy : y ∈ S) (hF : defines_surface_at 2 F S y)
    (hn : ‖normalize (n y)‖ = 1)
    (ho : ∀ v, fderiv ℝ F y v = 0 → ⟪normalize (n y), v⟫ = 0)
    (he : NormedSpace.normalize ∘ d =ᶠ[𝓝[S] y] NormedSpace.normalize ∘ n ∨
      NormedSpace.normalize ∘ d =ᶠ[𝓝[S] y] -(NormedSpace.normalize ∘ n)) :
    gapTangentialCurvature S d y = gapTangentialCurvature S n y := by
  rcases he with he | he
  · have he' : normalize (d y) = normalize (n y) := he.self_of_nhdsWithin hy
    have hd : fderivWithin ℝ (fun z => normalize (d z)) S y =
        fderivWithin ℝ (fun z => normalize (n z)) S y := he.fderivWithin_eq_of_mem hy
    simp only [gapTangentialCurvature, gapTangentialShape, he', hd]
  · simp only [gapTangentialCurvature, gapTangentialShape_eq_neg hy hF hn ho he,
      neg_apply, norm_neg]

/-- Cutoff energy is unchanged when the two normalized fields agree
locally up to one choice of sign. No differentiability of the test or
global orientation of the surface is required. -/
theorem gapCutoffEnergy_congr_normalize (hy : y ∈ S) (hF : defines_surface_at 2 F S y)
    (hn : ‖normalize (n y)‖ = 1)
    (ho : ∀ v, fderiv ℝ F y v = 0 → ⟪normalize (n y), v⟫ = 0)
    (he : NormedSpace.normalize ∘ d =ᶠ[𝓝[S] y] NormedSpace.normalize ∘ n ∨
      NormedSpace.normalize ∘ d =ᶠ[𝓝[S] y] -(NormedSpace.normalize ∘ n)) (φ : Space → ℝ) :
    gapCutoffEnergy S d φ y = gapCutoffEnergy S n φ y := by
  rw [gapCutoffEnergy, gapCutoffEnergy, gapTangentialCurvature_congr_normalize hy hF hn ho he]
  rcases he with he | he
  · rw [show normalize (d y) = normalize (n y) from he.self_of_nhdsWithin hy]
  · rw [show normalize (d y) = -normalize (n y) from he.self_of_nhdsWithin hy,
      gapTangentialGradient_neg]

/-- In particular, two local unit normals agreeing up to sign give
equal cutoff energies. -/
theorem gapCutoffEnergy_congr_normal (hy : y ∈ S) (hF : defines_surface_at 2 F S y)
    (hm : ‖m y‖ = 1) (ho : ∀ v, fderiv ℝ F y v = 0 → ⟪m y, v⟫ = 0)
    (he : n =ᶠ[𝓝[S] y] m ∨ n =ᶠ[𝓝[S] y] -m) (φ : Space → ℝ) :
    gapCutoffEnergy S n φ y = gapCutoffEnergy S m φ y := by
  refine gapCutoffEnergy_congr_normalize hy hF ?_ ?_ ?_ φ
  · rwa [normalize_eq_self_of_norm_eq_one hm]
  · rwa [normalize_eq_self_of_norm_eq_one hm]
  · rcases he with he | he
    · exact Or.inl (he.fun_comp NormedSpace.normalize)
    · right
      filter_upwards [he] with z hz
      simp only [Function.comp_apply, hz, Pi.neg_apply, normalize_neg]

end RemovableSingularityLean.LocalGeometry
