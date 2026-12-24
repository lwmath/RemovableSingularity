/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Density
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local unit normals on the comparison surface

§2. Normalize a regular defining gradient on an ambient
neighborhood, including on components where the displacement vanishes.
Two continuous choices of unit normal agree up to a single sign near
each surface point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace Manifold

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {U : Set Space} {x : Space} {f g : Space → ℝ} {n m : Space → Space}

/-- The oriented normal chosen by a local regular equation. -/
@[expose] noncomputable def gapLocalNormal (f : Space → ℝ) (y : Space) : Space :=
  NormedSpace.normalize (gradient f y)

/-- Euclidean tangent vectors do not depend on the regular equation. -/
theorem gap_surface_ker_iff (hx : x ∈ U) (hf : defines_surface_at 1 f U x)
    (hg : defines_surface_at 1 g U x) (v : Space) :
    fderiv ℝ f x v = 0 ↔ fderiv ℝ g x v = 0 := by
  have he := hf.ker_eq hg hx
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at he
  exact SetLike.ext_iff.mp he v

/-- A regular equation determines a C¹ unit normal in an ambient
neighborhood, still defining the original surface at all nearby points. -/
theorem gap_local_normal_eventually (hf : defines_surface_at 2 f U x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 (gapLocalNormal f) y ∧ ‖gapLocalNormal f y‖ = 1 ∧
      defines_surface_at 2 f U y ∧ ∀ v, fderiv ℝ f y v = 0 ↔ ⟪gapLocalNormal f y, v⟫ = 0 := by
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  have hg : ContDiffAt ℝ 1 (gradient f) x :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hc.fderiv_right (m := 1) (by norm_num))
  have hne : gradient f x ≠ 0 := by
    intro hz
    apply hf.2.1
    rw [mfderiv_eq_fderiv, ← toDual_gradient, hz, map_zero]
    ext v
    rfl
  have hn : ContDiffAt ℝ 1 (gapLocalNormal f) x :=
    ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg
  filter_upwards [hn.eventually (by simp), hg.continuousAt.eventually_ne hne,
    hc.eventually (by simp), hf.2.2.eventually_nhds] with y hny hgy hcy hey
  refine ⟨hny, NormedSpace.norm_normalize hgy,
    ⟨contMDiffAt_iff_contDiffAt.mpr hcy, ?_, hey⟩, ?_⟩
  · intro h
    apply hgy
    have hz : fderiv ℝ f y = 0 := by
      rw [mfderiv_eq_fderiv] at h
      ext v
      exact DFunLike.congr_fun h v
    rw [gradient, hz, map_zero]
  · intro v
    rw [gapLocalNormal, NormedSpace.normalize, real_inner_smul_left, inner_gradient_left,
      mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hgy))]

/-- Every embedded surface admits local ambient C¹ unit normals on
an open neighborhood of each point. -/
theorem exists_gap_local_normal (hU : embedded_surface U) (hx : x ∈ U) :
    ∃ f : Space → ℝ, ∃ V ∈ 𝓝 x, IsOpen V ∧ ContDiffOn ℝ 1 (gapLocalNormal f) V ∧
      (∀ y ∈ V, ‖gapLocalNormal f y‖ = 1) ∧ ∀ y ∈ U ∩ V, defines_surface_at 2 f U y ∧
        ∀ v, fderiv ℝ f y v = 0 ↔ ⟪gapLocalNormal f y, v⟫ = 0 := by
  obtain ⟨f, hf⟩ := hU x hx
  obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp (gap_local_normal_eventually hf)
  exact ⟨f, V, ho.mem_nhds hxV, ho, fun _ hy => (hV hy).1.contDiffWithinAt,
    fun _ hy => (hV hy).2.1, fun _ hy => (hV hy.2).2.2⟩

/-- The sign relating two continuous local unit normals is locally
constant on the surface. The two defining equations can vary pointwise. -/
theorem gap_normal_eventuallyEq_or_neg (hx : x ∈ U)
    (hcn : ContinuousWithinAt n U x) (hcm : ContinuousWithinAt m U x)
    (hn : ∀ᶠ y in 𝓝[U] x, ‖n y‖ = 1 ∧ ∃ f, defines_surface_at 1 f U y ∧
      ∀ v, fderiv ℝ f y v = 0 → ⟪n y, v⟫ = 0)
    (hm : ∀ᶠ y in 𝓝[U] x, ‖m y‖ = 1 ∧ ∃ g, defines_surface_at 1 g U y ∧
      ∀ v, fderiv ℝ g y v = 0 → ⟪m y, v⟫ = 0) :
    n =ᶠ[𝓝[U] x] m ∨ n =ᶠ[𝓝[U] x] (-m) := by
  have he : ∀ᶠ y in 𝓝[U] x, n y = m y ∨ n y = -m y := by
    filter_upwards [self_mem_nhdsWithin, hn, hm] with y hy hn' hm'
    obtain ⟨hn₁, f, hf, hnf⟩ := hn'
    obtain ⟨hm₁, g, hg, hmg⟩ := hm'
    apply hg.normal_eq_or_eq_neg hf hy (ν := m y) (η := n y)
    · exact norm_tangentSpace_vectorSpace.trans hm₁
    · exact norm_tangentSpace_vectorSpace.trans hn₁
    · rw [mfderiv_eq_fderiv]
      exact hmg
    · rw [mfderiv_eq_fderiv]
      exact hnf
  by_cases h : n x = m x
  · have hne : n x ≠ -m x := by
      intro h'
      have hi := congrArg (inner ℝ (m x)) (h.symm.trans h')
      rw [inner_neg_right, real_inner_self_eq_norm_sq, (hm.self_of_nhdsWithin hx).1] at hi
      norm_num at hi
    left
    filter_upwards [he, (hcn.sub hcm.neg).tendsto.eventually_ne (sub_ne_zero.mpr hne)]
      with y hy hdiff
    exact hy.resolve_right (sub_ne_zero.mp hdiff)
  · right
    filter_upwards [he, (hcn.sub hcm).tendsto.eventually_ne (sub_ne_zero.mpr h)]
      with y hy hdiff
    exact hy.resolve_left (sub_ne_zero.mp hdiff)

end RemovableSingularityLean.LocalGeometry
