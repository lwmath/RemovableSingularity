/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowChart
import RemovableSingularityLean.LocalGeometry.PolarInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ambient inverse of a regular surface parametrization

§5. Invert the projected map in graph coordinates and extend
the inverse by the affine projection. The resulting retraction agrees
locally with the graph retraction and hence has two derivatives.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature

theorem flux_invert {S U : Set E3} {X : ℝ × ℝ → E3} {p : ℝ × ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hx : ContDiffAt ℝ 1 X p) (hm : ∀ᶠ q in 𝓝 p, X q ∈ S)
    (hi : Function.Injective (fderiv ℝ X p)) :
    ∃ G : E3 → ℝ × ℝ, G (X p) = p ∧ ContDiffAt ℝ 1 G (X p) ∧
      (∀ᶠ q in 𝓝 p, G (X q) = q) ∧ (∀ᶠ x in 𝓝[S] (X p), X (G x) = x) ∧
      ContDiffAt ℝ 2 (fun x => X (G x)) (X p) := by
  obtain ⟨c, hc, _, _⟩ := MassChart.exists_at hs hp ho hm.self_of_nhds
  let F := c.coord ∘ X
  have hcoord : ContDiff ℝ 2 c.coord := c.P.contDiff.sub contDiff_const
  have hf : ContDiffAt ℝ 1 F p := (hcoord.of_le (by decide)).contDiffAt.comp p hx
  have ha : F p ∈ c.D := (c.coord_mem hc).1
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hx.continuousAt, hm⟩
  have hrep : c.X ∘ F =ᶠ[𝓝 p] X :=
    (ht.eventually (c.near hc)).mono fun _ h => (c.coord_mem h).2
  have hfi : Function.Injective (fderiv ℝ F p) := by
    have hder := hrep.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p (c.diff ha) (hf.differentiableAt one_ne_zero)] at hder
    intro v w h
    apply hi
    rw [← hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
  let A := {q | c.X (F q) = X q}
  have hA : A ∈ 𝓝 p := hrep
  obtain ⟨V, g, hv, hvp, _, hga, hg, he, hgp, hleft⟩ :=
    exists_polar_inverse (by simp) c.graph.1 ha hA hf hfi
  have hnear : ∀ᶠ x in 𝓝 (X p), c.coord x ∈ V :=
    hcoord.continuous.continuousAt.eventually (hv.eventually_mem hvp)
  have heq : X ∘ (g ∘ c.coord) =ᶠ[𝓝 (X p)] c.X ∘ c.coord := by
    filter_upwards [hnear] with x hx'
    have h : c.X (F (g (c.coord x))) = X (g (c.coord x)) := hga hx'
    exact h.symm.trans (congrArg c.X (he _ hx'))
  refine ⟨g ∘ c.coord, hgp, (hg.contDiffAt (hv.mem_nhds hvp)).comp (X p)
    (hcoord.of_le (by decide)).contDiffAt, hleft, ?_, ?_⟩
  · filter_upwards [heq.filter_mono nhdsWithin_le_nhds, c.near hc] with x he' hx'
    exact he'.trans (c.coord_mem hx').2
  have hX : ContDiffAt ℝ 2 c.X (F p) :=
    contDiffAt_const.add (c.i.toContinuousLinearMap.contDiff.contDiffAt.add
      ((c.graph.2.1.contDiffAt (c.graph.1.mem_nhds ha)).smul contDiffAt_const))
  exact (hX.comp (X p) hcoord.contDiffAt).congr_of_eventuallyEq heq

end RemovableSingularityLean.IntrinsicFlux
