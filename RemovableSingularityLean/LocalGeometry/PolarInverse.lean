/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local inversion of regular polar coordinates

§2. At a regular parameter of a C¹ map into a plane, the inverse
function theorem gives a C¹ branch. The endpoints and their inverse
parameters can both be confined to prescribed neighborhoods.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

/-- A local inverse at a parameter where the two coordinate directions
have linearly independent images. -/
theorem exists_polar_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {U : Set E} {P : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hx : F p ∈ U) (hp : P ∈ 𝓝 p)
    (hF : ContDiffAt ℝ 1 F p) (hinj : Function.Injective (fderiv ℝ F p)) :
    ∃ (V : Set E) (G : E → ℝ × ℝ), IsOpen V ∧ F p ∈ V ∧ V ⊆ U ∧ MapsTo G V P ∧
      ContDiffOn ℝ 1 G V ∧ (∀ x ∈ V, F (G x) = x) ∧ G (F p) = p ∧
      ∀ᶠ q in 𝓝 p, G (F q) = q := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hd
  have hr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, hd]
  let D := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ F p).toLinearMap hinj hr).toContinuousLinearEquiv
  have hD : HasFDerivAt F (D : (ℝ × ℝ) →L[ℝ] E) p :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  let G := hF.localInverse hD one_ne_zero
  have hg : ContDiffAt ℝ 1 G (F p) := hF.to_localInverse hD one_ne_zero
  have hs := hF.hasStrictFDerivAt hD one_ne_zero
  have hm : ∀ᶠ x in 𝓝 (F p), G x ∈ P := hs.localInverse_tendsto hp
  have he : ∀ᶠ x in 𝓝 (F p), x ∈ U ∧ G x ∈ P ∧ ContDiffAt ℝ 1 G x ∧ F (G x) = x :=
    (ho.eventually_mem hx).and (hm.and ((hg.eventually (by simp)).and hs.eventually_right_inverse))
  obtain ⟨V, hV, hv, hmem⟩ := mem_nhds_iff.mp he
  exact ⟨V, G, hv, hmem, fun _ h => (hV h).1, fun _ h => (hV h).2.1,
    fun _ h => (hV h).2.2.1.contDiffWithinAt, fun _ h => (hV h).2.2.2,
    hs.localInverse_apply_image, hs.eventually_left_inverse⟩

end RemovableSingularityLean.LocalGeometry
