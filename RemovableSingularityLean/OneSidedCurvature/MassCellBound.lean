/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAreaCell
public import RemovableSingularityLean.OneSidedCurvature.MassMeasurable
import RemovableSingularityLean.LocalGeometry.PolarComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Weighted estimate on a nearest-center cell in surface measure

§4. Given regular minimizing polar coordinates away from
a null set, derive positivity and continuity of the Jacobi factor,
integrate the ray estimate and transport both weights to the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

theorem mass_cell_bound (s c : ℝ) (hs : 2 < s) (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S C : Set E3} {rank : E3 → ℕ} {t H : ℝ} {z : E3}
      {w : E3 → ℝ} {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      embedded_surface S → 0 < t → 0 ≤ H → H * (2 * t) ^ 2 ≤ 1 / 8 →
      1 / (2 * t) < κ z →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → y ∈ M ∧ κ y ≤ 2 * κ z) →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) → κ z / 2 ≤ κ y) →
      (∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) →
      (∀ θ : ℝ, let γ := fun r => P (r, θ)
        let I := {r | (r, θ) ∈ J}
        let a := fun r => j (r, θ)
        I.Nonempty → Ioc 0 (c / κ z) ⊆ I ∧
          (∀ v ∈ I, 0 < v ∧ Ioc 0 v ⊆ I ∧ ∀ u ∈ Icc 0 v,
            γ u ∈ S ∧ δ z (γ u) = ENNReal.ofReal u ∧ δ z (γ v) = δ z (γ u) + δ (γ u) (γ v)) ∧
          ∀ R ∈ I, ∃ d K : ℝ → ℝ, a 0 = 0 ∧ d 0 = 1 ∧ ContinuousOn K (Icc 0 R) ∧
            ∀ u ∈ Icc 0 R, HasDerivAt a (d u) u ∧ HasDerivAt d (-K u * a u) u ∧
              K u ≤ H ∧ |K u| ≤ κ (γ u) ^ 2 ∧ ContDiffAt ℝ 1 γ u ∧
              (∀ᶠ v in 𝓝 u, γ v ∈ S) ∧ ‖deriv γ u‖ = 1) →
      MeasurableSet M → surfaceMeasure E3 (M \ P '' J) = 0 →
      IsSigmaCompact J → InjOn P J → (∀ q ∈ J, ContDiffAt ℝ 1 P q) →
      (∀ q ∈ J, let L := fderiv ℝ P q
        q.1 ≤ 2 * t ∧ ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
          ⟪L (0,1), L (0,1)⟫ = j q ^ 2) →
      (∫⁻ y in M, ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (B * t ^ s) * ∫⁻ y in M, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨B,hB,hest⟩ := mass_polar s c hs hc hc'
  refine ⟨B,hB,?_⟩
  intro S C rank t H z w P J j κ δ M hS ht hH hshort hq hcore hmin hw hdata
    hM hcov ho hin hP hg
  have hj (q) (hq : q ∈ J) : 0 < j q := by
    obtain ⟨r,θ⟩ := q
    obtain ⟨_,hray,hjac⟩ := hdata θ ⟨r,hq⟩
    obtain ⟨d,K,hzero,hone,_,hd⟩ := hjac r hq
    have hr := (hray r hq).1
    have hh := (sq_le_sq₀ hr.le (mul_pos zero_lt_two ht).le).mpr (hg _ hq).1
    exact polar_jacobi_pos hzero hone (fun _ hu => (hd _ hu).1) (fun _ hu => (hd _ hu).2.1)
      hH (fun _ hu => (hd _ hu).2.2.1) ⟨hr,le_rfl⟩
      (((mul_le_mul_of_nonneg_left hh hH).trans hshort).trans_lt (by norm_num))
  have hjc : ContinuousOn j J := by
    have hu : ContinuousOn (fun q => ‖fderiv ℝ P q (0,1)‖) J :=
      fun q h => (((hP q h).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).norm.continuousWithinAt
    refine hu.congr fun q h => ?_
    have he := (hg q h).2.2.2
    rw [real_inner_self_eq_norm_sq] at he
    exact ((sq_eq_sq₀ (norm_nonneg _) (hj q h).le).mp he).symm
  have hJ : MeasurableSet J := by
    obtain ⟨K,hK,hKs⟩ := ho
    rw [← hKs]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  obtain ⟨hD,hW,hG⟩ := mass_polar_measurable hS (show M ⊆ S from fun _ h => h.1)
    hM hw (zero_le_two.trans hs.le) hJ
    (fun q h => (hP q h).continuousAt.continuousWithinAt) hjc
  have he := mass_area_cell hM hcov ho hin hP hj (fun q h => (hg q h).2) hD
  rw [he,he,mul_left_comm]
  exact mul_le_mul_right (hest hS ht hH hshort hq hcore hmin hw hdata hD hW hG) _

end RemovableSingularityLean.OneSidedCurvature
