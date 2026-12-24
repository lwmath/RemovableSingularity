/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Inclination independent of the choice of local normal

§2. Compare the absolute cosine with a fixed unit vector. At each
surface point its local rate of change is controlled by the norm of
the second fundamental form. The extra unit can be made harmless on
all scales at most one.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

open scoped Manifold

/-- Absolute normal component. The normal need not be chosen continuously. -/
@[expose] noncomputable def tangentCosine (S : Set Space) (n y : Space) : ℝ :=
  |⟪gapBaseNormal S y y, n⟫|

theorem tangentCosine_eq_local (hS : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (n : Space) :
    tangentCosine S n x = |⟪gapLocalNormal f x, n⟫| := by
  obtain ⟨g, hg, he⟩ := exists_tangent_equation hS hx
  obtain ⟨_, hn, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨_, hm, _, hp⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num), hg.2⟩
  have heq : gapLocalNormal g x = gapLocalNormal f x ∨
      gapLocalNormal g x = -gapLocalNormal f x := by
    apply hf'.normal_eq_or_eq_neg hg' hx (ν := gapLocalNormal f x) (η := gapLocalNormal g x)
    · exact norm_tangentSpace_vectorSpace.trans hn
    · exact norm_tangentSpace_vectorSpace.trans hm
    · rw [mfderiv_eq_fderiv]
      exact fun v => (ho v).mp
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hp v).mp
  rw [tangentCosine, he]
  rcases heq with heq | heq
  · rw [heq]
  · rw [heq, inner_neg_left, abs_neg]

theorem tangentCosine_eventuallyEq (hS : embedded_surface S) (hx : x ∈ S) (n : Space) :
    tangentCosine S n =ᶠ[𝓝[S] x] fun y => |⟪gapBaseNormal S x y, n⟫| := by
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hx
  rw [he]
  filter_upwards [self_mem_nhdsWithin, (gap_local_normal_eventually hf).filter_mono
    nhdsWithin_le_nhds] with z hz h'
  exact tangentCosine_eq_local hS hz h'.2.2.1 n

theorem continuousOn_tangentCosine (hS : embedded_surface S) (n : Space) :
    ContinuousOn (tangentCosine S n) S := by
  intro x hx
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hx
  have he' := tangentCosine_eventuallyEq hS hx n
  rw [he] at he'
  have hc := (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt
  exact (hc.inner continuousAt_const).abs.continuousWithinAt.congr_of_eventuallyEq he'
    (he'.self_of_nhdsWithin hx)

theorem eventually_tangentCosine_le (hS : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hC : gapBaseCurvature S x ≤ C) :
    ∀ᶠ y in 𝓝[S] x, tangentCosine S n x - tangentCosine S n y ≤ (C + 1) * dist x y := by
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hx
  have hl := tangentCosine_eventuallyEq hS hx n
  rw [he] at hl
  have he' := hl.self_of_nhdsWithin hx
  rw [gapBaseCurvature, he] at hC
  have hd := hasFDerivWithinAt_gapLocalNormal_shape hx hf
  filter_upwards [hl, hd.isLittleO.def (show (0 : ℝ) < 1 from zero_lt_one)] with y hy h'
  rw [he', hy, dist_comm, dist_eq_norm]
  let N := gapLocalNormal f
  let D := gapTangentialShape S N x
  have hu : ‖N y - N x - D (y - x)‖ ≤ 1 * ‖y - x‖ := h'
  have hb : ‖D (y - x)‖ ≤ C * ‖y - x‖ :=
    (norm_gapTangentialShape_le S N x _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  calc
    _ ≤ |⟪N x, n⟫ - ⟪N y, n⟫| := abs_sub_abs_le_abs_sub _ _
    _ = |⟪N y - N x, n⟫| := by rw [inner_sub_left, abs_sub_comm]
    _ ≤ ‖N y - N x‖ := by simpa only [hn, mul_one] using abs_real_inner_le_norm (N y - N x) n
    _ ≤ _ := by linarith [norm_le_norm_sub_add (N y - N x) (D (y - x))]

end RemovableSingularityLean.LocalGeometry
