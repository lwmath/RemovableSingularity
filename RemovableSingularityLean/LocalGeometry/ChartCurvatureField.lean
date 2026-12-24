/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartConnectionField
public import RemovableSingularityLean.LocalGeometry.ChartCurvature
public import RemovableSingularityLean.LocalGeometry.ChartDensity

/-!
# Realizing the normal forms by derivatives of tangent fields

§2. Project constant coordinate vectors onto nearby level
sets along the fixed normal at the base point. The derivative of this family
gives the bilinear map in the curvature comparison. On the Riemannian side
its corrected transport is the Levi-Civita derivative of the lifted fields.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter CovariantDerivative
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {y n : E3} {T : E3 → E3 →L[ℝ] E3}

/-- A regular C² equation gives a unit normal and a C¹ family of linear
maps extending each tangent vector to a field tangent to nearby levels. -/
theorem exists_chart_tangent_family {S : Set E3} {f : E3 → ℝ}
    (hf : defines_surface_at 2 f S y) :
    ∃ (n : E3) (T : E3 → E3 →L[ℝ] E3), ‖n‖ = 1 ∧
      (∀ u, fderiv ℝ f y u = 0 ↔ inner ℝ n u = 0) ∧ ContDiffAt ℝ 1 T y ∧
      (∀ v : (ℝ ∙ n)ᗮ, T y v = v) ∧
      ∀ᶠ z in 𝓝 y, ∀ v, fderiv ℝ f z (T z v) = 0 := by
  have hf' : defines_surface_at 1 f S y := ⟨hf.1.of_le (by norm_num), hf.2⟩
  obtain ⟨ν, hν, ho⟩ := hf'.exists_unit_normal
  let n := NormedSpace.fromTangentSpace (𝕜 := ℝ) y ν
  have hn : ‖n‖ = 1 := norm_tangentSpace_vectorSpace.symm.trans hν
  have hk (u : E3) : fderiv ℝ f y u = 0 ↔ inner ℝ n u = 0 := by
    rw [mfderiv_eq_fderiv] at ho
    exact ho u
  have hn' : fderiv ℝ f y n ≠ 0 := by
    rw [Ne, hk, real_inner_self_eq_norm_sq, hn, one_pow]
    exact one_ne_zero
  let T := fun z => ContinuousLinearMap.id ℝ E3 -
    (fderiv ℝ f z).smulRight ((fderiv ℝ f z n)⁻¹ • n)
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
    (contMDiffAt_iff_contDiffAt.mp hf.1).fderiv_right (by decide)
  have hcn : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z n) y := hc.clm_apply contDiffAt_const
  refine ⟨n, T, hn, hk, contDiffAt_const.sub
    (hc.smulRight ((hcn.inv hn').smul contDiffAt_const)), ?_, ?_⟩
  · intro v
    have hv := (hk v).mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property)
    change (v : E3) - fderiv ℝ f y v • _ = _
    rw [hv, zero_smul, sub_zero]
  · filter_upwards [hcn.continuousAt.eventually_ne hn'] with z hz v
    change fderiv ℝ f z (v - fderiv ℝ f z v • ((fderiv ℝ f z n)⁻¹ • n)) = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hz,
      mul_one, sub_self]

private theorem fderiv_apply_vector (hT : DifferentiableAt ℝ T y) (u v : E3) :
    fderiv ℝ (fun z => T z v) y u = fderiv ℝ T y u v := by
  have h := hT.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)
  rw [h.fderiv]
  simp

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3}
  (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
  (hy : y ∈ e.target)

include he hs hy

/-- A direction extended by a differentiable family is transported by
the actual Levi-Civita derivative of its lifted field. -/
theorem transportSecondDerivative_leviCivita (hT : DifferentiableAt ℝ T y)
    (u v : E3) (hv : T y v = v) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    let L := chartLift e y
    transportSecondDerivative L (fderiv ℝ T y) (chartConnection e y) (L u) (L v) =
      leviCivitaConnection I₃ N (chartField e (fun z => T z v)) (e.symm y) (L u) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  have hL : (chartLift e y).IsInvertible := ⟨hd.symm.mfderiv hy, rfl⟩
  have hV : DifferentiableAt ℝ (fun z => T z v) y := hT.clm_apply (differentiableAt_const v)
  dsimp only
  rw [leviCivita_chartField he hs hy hV, fderiv_apply_vector hT, hv,
    transportSecondDerivative_apply hL]

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
/-- The differential of the inverse chart takes the coordinate tangent
plane into the orthogonal complement of the transported normal. -/
theorem chartLift_mem_normal_plane (n : E3) (u : (ℝ ∙ n)ᗮ) :
    chartLift e y u ∈ (ℝ ∙ chartNormal e y n)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_chartNormal_chartLift he hs hy]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property

/-- Identify the two forms in `chart_curvature_bounds` with the signed
normal components of ordinary and covariant derivatives of the same
extension. An extension tangent to all nearby levels is supplied by
`exists_chart_tangent_family`. -/
theorem chart_normal_forms_leviCivita (hn : ‖n‖ = 1) (hT : DifferentiableAt ℝ T y)
    (hfix : ∀ v : (ℝ ∙ n)ᗮ, T y v = v) (u v : (ℝ ∙ n)ᗮ) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    let L := chartLift e y
    let D := fderiv ℝ T y
    let V := fun z => T z v
    let B := chartNormal e y n
    let R := normalSecondForm B (transportSecondDerivative L D (chartConnection e y))
    normalSecondForm n D u v = -inner ℝ n (fderiv ℝ V y u) ∧
    R ⟨L u, chartLift_mem_normal_plane he hs hy n u⟩
        ⟨L v, chartLift_mem_normal_plane he hs hy n v⟩ =
      -inner ℝ (NormedSpace.normalize B) (leviCivitaConnection I₃ N (chartField e V) (e.symm y)
        (L u)) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  dsimp only
  constructor
  · rw [normalSecondForm_apply, NormedSpace.normalize_eq_self_of_norm_eq_one hn,
      fderiv_apply_vector hT]
  · rw [normalSecondForm_apply]
    exact congrArg (fun z => -inner ℝ (NormedSpace.normalize (chartNormal e y n)) z)
      (transportSecondDerivative_leviCivita he hs hy hT u v (hfix v))

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
/-- For a surface in the manifold, the lifted extensions used in
`chart_normal_forms_leviCivita` are tangent to the original levels too.
The two tangent planes are the kernels of the respective differentials. -/
theorem exists_chart_tangent_family_of_surface {S : Set N} {f : N → ℝ}
    (hf : defines_surface_at 2 f S (e.symm y)) :
    ∃ (n : E3) (T : E3 → E3 →L[ℝ] E3), ‖n‖ = 1 ∧ ContDiffAt ℝ 1 T y ∧
      (∀ v : (ℝ ∙ n)ᗮ, T y v = v) ∧
      (∀ u, fderiv ℝ (f ∘ e.symm) y u = 0 ↔ inner ℝ n u = 0) ∧
      (∀ w, mfderiv I₃ I₁ f (e.symm y) w = 0 ↔ inner ℝ (chartNormal e y n) w = 0) ∧
      ∀ᶠ z in 𝓝 y, ∀ v, fderiv ℝ (f ∘ e.symm) z (T z v) = 0 ∧
        mfderiv I₃ I₁ f (e.symm z) (chartField e (fun x => T x v) (e.symm z)) = 0 := by
  obtain ⟨n, T, hn, hk, hT, hfix, ht⟩ :=
    exists_chart_tangent_family (defines_surface_at_chart he hs hy hf)
  have hc {z : E3} (hz : z ∈ e.target) (hd : MDifferentiableAt I₃ I₁ f (e.symm z)) (u : E3) :
      mfderiv I₃ I₁ f (e.symm z) (chartLift e z u) = fderiv ℝ (f ∘ e.symm) z u := by
    have h := mfderiv_comp_apply z hd
      ((hs.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) u
    rw [mfderiv_eq_fderiv] at h
    exact h.symm
  refine ⟨n, T, hn, hT, hfix, hk, ?_, ?_⟩
  · intro w
    obtain ⟨u, rfl⟩ := (chartLift_bijective he hs hy).2 w
    rw [hc hy (hf.1.mdifferentiableAt (by norm_num)), inner_chartNormal_chartLift he hs hy]
    exact hk u
  · filter_upwards [ht, e.open_target.mem_nhds hy] with z htz hz v
    refine ⟨htz v, ?_⟩
    rw [chartField_apply he hs hz]
    by_cases hd : MDifferentiableAt I₃ I₁ f (e.symm z)
    · exact (hc hz hd _).trans (htz v)
    · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
      rfl

end RemovableSingularityLean.LocalGeometry
