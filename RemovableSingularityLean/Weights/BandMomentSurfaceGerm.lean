/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightSurface
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Tangential derivatives of the local representatives

The weak equation uses a coefficient composed with the old
retraction. The exchange formula differentiates the coefficient of
the recentered list. Their ambient derivatives can differ, but the
tangential derivatives agree.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

variable {S : Set E3} {z : E3} {q p : E3 → E3} {h h' w v : E3 → ℝ}
  {F : E3 → E3 → ℝ} {E Z : E3 → Fin 2 → E3}

theorem band_moment_tangent_germ (hq : q z = z) (hm : ∀ᶠ u in 𝓝 z, q u ∈ S)
    (hd : HasFDerivAt q (svProj (gapBaseNormal S z z)) z)
    (hh : DifferentiableAt ℝ h z) (hh' : DifferentiableAt ℝ h' z)
    (he : h =ᶠ[𝓝[S] z] h') :
    bandTangent (gapBaseNormal S z z) h z = bandTangent (gapBaseNormal S z z) h' z := by
  have ht : Tendsto q (𝓝 z) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hq] using hd.continuousAt.tendsto,hm⟩
  have hh₀ : DifferentiableAt ℝ h (q z) := by rwa [hq]
  have hh₁ : DifferentiableAt ℝ h' (q z) := by rwa [hq]
  have he' : h ∘ q =ᶠ[𝓝 z] h' ∘ q := ht.eventually he
  have hD := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hh₀ hd.differentiableAt,fderiv_comp z hh₁ hd.differentiableAt,
    hq,hd.fderiv] at hD
  apply ext_inner_right ℝ
  intro u
  rw [bandTangent,bandTangent,tube_proj_inner,tube_proj_inner,toDual_symm_apply,toDual_symm_apply]
  exact DFunLike.congr_fun hD u

theorem band_moment_surface_germ (hz : z ∈ S)
    (hp : p z = z) (hp' : DifferentiableAt ℝ p z)
    (hpS : ∀ᶠ u in 𝓝 z, p u ∈ S) (hp₀ : ∀ᶠ u in 𝓝[S] z, p u = u)
    (hq : q z = z) (hm : ∀ᶠ u in 𝓝 z, q u ∈ S)
    (hd : HasFDerivAt q (svProj (gapBaseNormal S z z)) z)
    (hh : DifferentiableAt ℝ h z) (hh' : DifferentiableAt ℝ h' z)
    (he : h =ᶠ[𝓝[S] z] h') (hv : DifferentiableAt ℝ v z) (hw : w =ᶠ[𝓝[S] z] v)
    (F : E3 → E3 → ℝ) (E Z : E3 → Fin 2 → E3) :
    let n := gapBaseNormal S z z
    let A := fun j => gapTangentialShape S (gapBaseNormal S z) z (E z j)
    bandHeightField S h w z = bandHeightField S h' v z ∧
    bandHeightDensity F S h (w ∘ p) E Z z = bandHeightDensity F S h' v E Z z ∧
    bandHeightResidual F z n (E z) A h (Z z) = bandHeightResidual F z n (E z) A h' (Z z) := by
  intro n A
  have ht : Tendsto p (𝓝 z) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hp] using hp'.continuousAt.tendsto,hpS⟩
  have hw' : w ∘ p =ᶠ[𝓝 z] v ∘ p := ht.eventually hw
  have hwD : DifferentiableAt ℝ (w ∘ p) z :=
    ((show DifferentiableAt ℝ v (p z) by rwa [hp]).comp z hp').congr_of_eventuallyEq hw'
  have hw₀ : w ∘ p =ᶠ[𝓝[S] z] v := by
    filter_upwards [hp₀,hw] with u hu he'
    rwa [Function.comp_apply,hu]
  have h₁ := band_moment_tangent_germ hq hm hd hh hh' he
  have h₂ := band_moment_tangent_germ hq hm hd hwD hv hw₀
  simp only [n,A,bandHeightField,bandHeightDensity,bandProductTrace,bandHeightResidual,
    he.eq_of_nhdsWithin hz,hw.eq_of_nhdsWithin hz,hw₀.eq_of_nhdsWithin hz,h₁,h₂,and_self]

theorem band_moment_surface_zero (hp : p z = z) (hp' : ContinuousAt p z)
    (hpS : ∀ᶠ u in 𝓝 z, p u ∈ S) (hw : w =ᶠ[𝓝[S] z] fun _ => 0)
    (F : E3 → E3 → ℝ) (h : E3 → ℝ) (E Z : E3 → Fin 2 → E3) :
    bandHeightField S h w z = 0 ∧ bandHeightDensity F S h (w ∘ p) E Z z = 0 := by
  have ht : Tendsto p (𝓝 z) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hp] using hp'.tendsto,hpS⟩
  have he : w ∘ p =ᶠ[𝓝 z] fun _ => 0 := ht.eventually hw
  have hd : fderiv ℝ (w ∘ p) z = 0 := by rw [he.fderiv_eq,fderiv_const_apply]
  have hw' : w z = 0 := by simpa only [Function.comp_apply,hp] using he.self_of_nhds
  simp [bandHeightField,bandHeightDensity,bandProductTrace,bandTangent,joDiv,
    hd,hw',hp]

end RemovableSingularityLean.Weights