/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import RemovableSingularityLean.LocalGeometry.LogGapCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A regular domain for normal coordinates

For the local variations of §2, choose one open set on which the
normal coordinates and their differentials are injective. Any C¹ height
graph in this set then has injective differential.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set
open scoped RealInnerProductSpace Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {X n : Plane → Space}

private theorem contDiffAt_normal_coordinates {p : Plane × ℝ}
    (hX : ContDiffAt ℝ 1 X p.1) (hn : ContDiffAt ℝ 1 n p.1) :
    ContDiffAt ℝ 1 (fun q : Plane × ℝ => X q.1 + q.2 • n q.1) p :=
  (hX.comp p contDiffAt_fst).add (contDiffAt_snd.smul (hn.comp p contDiffAt_fst))

/-- The height bound supplies an invertible normal coordinate derivative.
The inverse function theorem and openness of injectivity give a common
neighborhood for the map and its derivatives. -/
theorem exists_gap_tube_domain {x₀ : Plane} {z : ℝ} {e : Plane ≃L[ℝ] Plane}
    {i : Plane →ₗᵢ[ℝ] Space} {A : Plane →L[ℝ] Plane}
    (hX : ContDiffAt ℝ 1 X x₀) (hn : ContDiffAt ℝ 1 n x₀)
    (hunit : ‖n x₀‖ = 1) (hi : ∀ v, ⟪n x₀, i v⟫ = 0)
    (hdX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x₀)
    (hdn : HasFDerivAt n (i.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)) x₀)
    (hz : 0 ≤ z) (hsmall : z * ‖A‖ ≤ 1 / 2) :
    let F := fun p : Plane × ℝ => X p.1 + p.2 • n p.1
    ∃ P : Set (Plane × ℝ), IsOpen P ∧ (x₀, z) ∈ P ∧ InjOn F P ∧
      ∀ p ∈ P, Function.Injective (fderiv ℝ F p) := by
  intro F
  have hd : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ Space := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  obtain ⟨D, hD⟩ := exists_gap_coordinate_deriv hd hunit hi hdX hdn hz hsmall
  have hF : ContDiffAt ℝ 1 F (x₀, z) := contDiffAt_normal_coordinates hX hn
  let J := hF.toOpenPartialHomeomorph F hD one_ne_zero
  have hJ : (x₀, z) ∈ J.source := hF.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have hinj : Function.Injective (fderiv ℝ F (x₀, z)) := by
    rw [hD.fderiv]
    exact D.injective
  have he : ∀ᶠ p in 𝓝 (x₀, z), Function.Injective (fderiv ℝ F p) :=
    (hF.continuousAt_fderiv one_ne_zero).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem hinj)
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp he
  exact ⟨J.source ∩ U, J.open_source.inter ho, ⟨hJ, hp⟩, J.injOn.mono inter_subset_left,
    fun _ h => hU h.2⟩

/-- A graph is regular wherever it lies in regular normal coordinates.
The differential of the lifted graph has the identity as first component. -/
theorem gap_graph_regular {z : Plane → ℝ} {x : Plane}
    (hX : ContDiffAt ℝ 1 X x) (hn : ContDiffAt ℝ 1 n x) (hz : ContDiffAt ℝ 1 z x)
    (hi : Function.Injective
      (fderiv ℝ (fun p : Plane × ℝ => X p.1 + p.2 • n p.1) (x, z x))) :
    Function.Injective (fderiv ℝ (fun y => X y + z y • n y) x) := by
  let F := fun p : Plane × ℝ => X p.1 + p.2 • n p.1
  have hF : ContDiffAt ℝ 1 F (x, z x) := contDiffAt_normal_coordinates hX hn
  have hlift := (hasFDerivAt_id x).prodMk (hz.differentiableAt one_ne_zero).hasFDerivAt
  have hgraph := (hF.differentiableAt one_ne_zero).hasFDerivAt.comp x hlift
  change Function.Injective (fderiv ℝ (F ∘ fun y => (id y, z y)) x)
  rw [hgraph.fderiv]
  exact fun _ _ h => congrArg Prod.fst (hi h)

end RemovableSingularityLean.LocalGeometry
