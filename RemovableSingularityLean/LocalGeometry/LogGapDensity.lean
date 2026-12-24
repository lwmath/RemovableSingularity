/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Density

/-!
# Density on a regular parametrized surface

§1 and §2. The normal used in the Euclidean surface
density spans the normal line of any regular local parametrization. The even
one-homogeneous extension therefore evaluates on an oriented area vector
as the density times the vector's norm. Equal surface germs also give equal
densities, as needed away from the support of a height variation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Manifold Topology InnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)

variable {G : W × W → ℝ} {S T : Set W} {a b : ℝ}

/-- The range of an injective differential in the plane orthogonal to a unit
normal fills that plane. Thus every other normal lies on the same line. -/
private theorem mem_normal_line {L : E →L[ℝ] W} {n q : W}
    (hi : Function.Injective L) (hn : ‖n‖ = 1)
    (ho : ∀ v, inner ℝ n (L v) = 0) (hq : ∀ v, inner ℝ q (L v) = 0) :
    q ∈ ℝ ∙ n := by
  have he : L.range = (ℝ ∙ n)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho v)
    · let : Fact (Module.finrank ℝ W = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
      have hn0 : n ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
      exact (LinearMap.finrank_range_of_inj (f := L.toLinearMap) hi).trans
        (finrank_euclideanSpace_fin.trans
          (Submodule.finrank_orthogonal_span_singleton hn0).symm)
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ n), ← he, Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  exact hq v

/-- Evaluate the even extension on any normal to the parametrization,
including a zero vector. The chart need only take values in the surface locally. -/
theorem gap_surface_density_mul {f : E → W} {x : E} {q : W}
    (hG : ∀ (y v : W) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : surface_density (fun y v => G (y, v)) S (f x) a)
    (hf : DifferentiableAt ℝ f x) (hi : Function.Injective (fderiv ℝ f x))
    (hmem : ∀ᶠ y in 𝓝 x, f y ∈ S)
    (hq : ∀ v, inner ℝ q (fderiv ℝ f x v) = 0) :
    ‖q‖ * a = G (f x, q) := by
  obtain ⟨_, g, ν, hg, hn, ho, rfl⟩ := hs
  have hg' : DifferentiableAt ℝ g (f x) :=
    (contMDiffAt_iff_contDiffAt.mp hg.1).differentiableAt (by norm_num)
  have he : g ∘ f =ᶠ[𝓝 x] Function.const E 0 := by
    filter_upwards [hmem, hf.continuousAt.eventually hg.2.2] with z hz he
    exact he.mp hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hg' hf, fderiv_const] at hd
  let n : W := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x) ν
  have hn' : ‖n‖ = 1 := norm_tangentSpace_vectorSpace.symm.trans hn
  have ho' (v : E) : inner ℝ n (fderiv ℝ f x v) = 0 := by
    apply ho (fderiv ℝ f x v)
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun hd v
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (mem_normal_line hi hn' ho' hq)
  rw [norm_smul, Real.norm_eq_abs, hn', mul_one, hG]
  rfl

/-- Agreement on a neighborhood suffices for the two densities to agree. -/
theorem gap_surface_density_congr {y : W}
    (hG : ∀ (z v : W) (r : ℝ), G (z, r • v) = |r| * G (z, v))
    (he : S =ᶠ[𝓝 y] T)
    (ha : surface_density (fun z v => G (z, v)) S y a)
    (hb : surface_density (fun z v => G (z, v)) T y b) : a = b := by
  obtain ⟨hy, g, ν, hg, hn, ho, rfl⟩ := ha
  obtain ⟨_, k, η, hk, hm, hp, rfl⟩ := hb
  have hk' : defines_surface_at 1 k S y := by
    refine ⟨hk.1, hk.2.1, ?_⟩
    filter_upwards [he.mem_iff, hk.2.2] with z hz hz'
    exact hz.trans hz'
  rcases hg.normal_eq_or_eq_neg hk' hy hn hm ho hp with rfl | rfl
  · rfl
  · have hneg (n : W) : G (y, n) = G (y, -n) := by
      rw [← neg_one_smul ℝ n, hG, abs_neg, abs_one, one_mul]
    exact hneg ν

end RemovableSingularityLean.LocalGeometry
