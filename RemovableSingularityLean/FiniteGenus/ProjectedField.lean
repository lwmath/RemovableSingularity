/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneEnergy
public import RemovableSingularityLean.FiniteGenus.MovingNormal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The field on a height cut

§3. Define the field on the actual surface by orthogonal
projection. The local formula uses either choice of unit normal.
Only the normalized spatial gradient of the height needs to be C¹.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace Submodule
open scoped RealInnerProductSpace ContDiff Manifold

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {x p n : E3} {φ : Plane → E3} {u f : E3 → ℝ} {R ε : ℝ}

/-- Projection onto the tangent plane, extended by zero off the surface. -/
@[expose] noncomputable def surfaceProjection (hs : embedded_surface S) (x : E3) :
    E3 →L[ℝ] E3 := by
  classical
  exact if hx : x ∈ S then (fderiv ℝ (hs x hx).choose x).ker.starProjection else 0

/-- The projected field for either sign of the superlevel cut. -/
@[expose] noncomputable def cutField (hs : embedded_surface S) (u : E3 → ℝ)
    (ε : ℝ) (x : E3) : E3 :=
  (-ε) • surfaceProjection hs x (normalize (gradient u x))

theorem surfaceProjection_of_equation (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) :
    surfaceProjection hs x = (fderiv ℝ f x).ker.starProjection := by
  classical
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  have hg := (hs x hx).choose_spec
  have hg' : defines_surface_at 1 (hs x hx).choose S x :=
    ⟨hg.1.of_le (by norm_num), hg.2⟩
  have he := hg'.ker_eq hf' hx
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at he
  rw [surfaceProjection, dite_eq_left hx]
  have hker : (fderiv ℝ (hs x hx).choose x).ker = (fderiv ℝ f x).ker := he
  exact congrArg (fun P : Submodule ℝ E3 => P.starProjection) hker

theorem normal_chart.project (h : normal_chart S x n φ) (hs : embedded_surface S)
    (v : E3) : surfaceProjection hs x v = v - ⟪v, n⟫ • n := by
  have hx : x ∈ S := h.2.1 ▸ h.2.2.2.1.self_of_nhds
  obtain ⟨f, hf⟩ := hs x hx
  obtain ⟨i, hi, he⟩ := h.2.2.2.2.2.1
  have hker (w : E3) : w ∈ (fderiv ℝ f x).ker ↔ ⟪n, w⟫ = 0 := by
    change fderiv ℝ f x w = 0 ↔ _
    simp only [h.tangent hf, he, hi]
  rw [surfaceProjection_of_equation hs hx hf]
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hker, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      h.1, one_pow, mul_one, real_inner_comm, sub_self]
  · intro w hw
    rw [sub_sub_cancel, real_inner_smul_left, (hker w).mp hw, mul_zero]

/-- The actual field is tangent, for every local equation of the surface. -/
theorem cutField_tangent (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) :
    fderiv ℝ f x (cutField hs u ε x) = 0 := by
  rw [cutField, surfaceProjection_of_equation hs hx hf, map_smul]
  have h := (fderiv ℝ f x).ker.starProjection_apply_mem (normalize (gradient u x))
  exact (congrArg ((-ε) • ·) (show fderiv ℝ f x _ = 0 from h)).trans (smul_zero _)

/-- Pairing on a tangent vector identifies the field with the outward
conormal on regular levels, up to a positive factor. -/
theorem cutField_inner (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) {v : E3} (hv : fderiv ℝ f x v = 0) :
    ⟪cutField hs u ε x, v⟫ = -ε * (‖gradient u x‖⁻¹ * fderiv ℝ u x v) := by
  rw [cutField, surfaceProjection_of_equation hs hx hf, real_inner_smul_left]
  have he := starProjection_inner_eq_zero (K := (fderiv ℝ f x).ker)
    (normalize (gradient u x)) v hv
  rw [inner_sub_left] at he
  rw [← sub_eq_zero.mp he, NormedSpace.normalize, real_inner_smul_left, inner_gradient_left]

/-- The zeros on the truncated surface are precisely the critical points
of the restriction. No orientation of the surface is needed. -/
theorem cutField_zero_iff (hs : embedded_surface S) (hx : x ∈ S ∩ closedBall p R)
    (hε : ε ≠ 0) :
    cutField hs u ε x = 0 ↔ x ∈ surface_critical S p R u := by
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := hs x hx.1
    refine ⟨hx, f, hf, fun v hv => ?_⟩
    by_cases h : gradient u x = 0
    · rw [← inner_gradient_left, h, inner_zero_left]
    have he := cutField_inner (u := u) (ε := ε) hs hx.1 hf hv
    rw [hz, inner_zero_left] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hε))).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mpr h))
  · rintro ⟨_, f, hf, h⟩
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have ht := cutField_tangent (u := u) (ε := ε) hs hx.1 hf
    rw [cutField_inner hs hx.1 hf ht, h _ ht, mul_zero, mul_zero]

/-- Local unit normals computed from the level equation give the same projection
on the entire surface patch. -/
theorem local_projection_normal (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ ν : E3 → E3, ContDiffAt ℝ 1 ν x ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → ‖ν y‖ = 1 ∧
        (∀ v, surfaceProjection hs y v = v - ⟪v, ν y⟫ • ν y) ∧
        ∃ g : E3 → ℝ, defines_surface_at 2 g S y ∧
          ∀ v, fderiv ℝ g y v = 0 → ⟪ν y, v⟫ = 0 := by
  obtain ⟨f, hf⟩ := hs x hx
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  have hg : ContDiffAt ℝ 1 (gradient f) x :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hc.fderiv_right (m := 1) (by norm_num))
  have hn : gradient f x ≠ 0 := by
    intro hz
    exact (strict_surface_equation hf).2 (ContinuousLinearMap.ext fun v => by
      rw [← inner_gradient_left, hz, inner_zero_left, zero_apply])
  refine ⟨NormedSpace.normalize ∘ gradient f,
    (((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id).comp x hg, ?_⟩
  filter_upwards [hc.eventually (by norm_num), hg.continuousAt.eventually_ne hn,
    hf.2.2.eventually_nhds] with y hy hy' he hyS
  have hf' : defines_surface_at 2 f S y := by
    refine ⟨contMDiffAt_iff_contDiffAt.mpr hy, ?_, he⟩
    intro hz
    rw [mfderiv_eq_fderiv] at hz
    have hz' : fderiv ℝ f y = 0 := by ext v; exact DFunLike.congr_fun hz v
    exact hy' (by rw [gradient, hz', map_zero])
  have hu := norm_normalize hy'
  have ht (v : E3) : fderiv ℝ f y v = 0 ↔ ⟪NormedSpace.normalize (gradient f y), v⟫ = 0 := by
    rw [NormedSpace.normalize, real_inner_smul_left, inner_gradient_left, mul_eq_zero,
      or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hy'))]
  obtain ⟨ψ, hψ⟩ := normal_chart_of_equation hyS hf' hu ht
  exact ⟨hu, hψ.project hs, f, hf', fun v => (ht v).mp⟩

theorem cutField_contDiffWithinAt (hs : embedded_surface S) (hx : x ∈ S)
    (hc : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x) :
    ContDiffWithinAt ℝ 1 (cutField hs u ε) S x := by
  obtain ⟨ν, hν, he⟩ := local_projection_normal hs hx
  have hh := (hc.sub ((hc.inner ℝ hν).smul hν)).const_smul (-ε)
  apply hh.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with y hy hyS
  rw [cutField, (hy hyS).2.1]
  rfl

end RemovableSingularityLean.FiniteGenus
