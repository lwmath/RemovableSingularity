/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Vanishing of the tangential gradient at a surface minimum

At zero tilt the norm of the projected normal may fail to be
differentiable. The relative derivative convention still gives zero
tangential gradient. In the differentiable case a chart retraction
reduces the assertion to an ambient minimum.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

/-- At a local minimum relative to the embedded surface, the projected
gradient vanishes, including at points of relative nondifferentiability. -/
theorem tube_minimum {S : Set E3} {x : E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hm : IsLocalMinOn f S x) :
    gapBaseGradient S f x = 0 := by
  by_cases hf : DifferentiableWithinAt ℝ f S x
  · obtain ⟨g,hg⟩ := hs x hx
    obtain ⟨X,s,P,ho,h₀,hx₀,hX,_,hS,_,hinv,hcover⟩ := exists_gap_surface_chart hg hx
    let π := fun y => P (y - x)
    let r := X ∘ π
    have hπ : DifferentiableAt ℝ π x :=
      P.differentiableAt.comp x (differentiableAt_id.sub_const x)
    have hπ₀ : π x = 0 := by simp [π]
    have hrx : r x = x := by rw [show r x = X (π x) from rfl, hπ₀, hx₀]
    have hd : DifferentiableAt ℝ r x := by
      have h := (hX.contDiffAt (ho.mem_nhds h₀)).differentiableAt (by decide)
      exact DifferentiableAt.comp x (show DifferentiableAt ℝ X (π x) by rwa [hπ₀]) hπ
    have hrS : ∀ᶠ y in 𝓝 x, r y ∈ S := by
      have ht := hπ.continuousAt.tendsto
      rw [hπ₀] at ht
      exact (ht.eventually (ho.eventually_mem h₀)).mono fun _ hy => hS hy
    have ht : Tendsto r (𝓝 x) (𝓝[S] x) := by
      have hc := hd.continuousAt.tendsto
      rw [hrx] at hc
      exact tendsto_nhdsWithin_iff.mpr ⟨hc,hrS⟩
    have hmin : IsLocalMin (f ∘ r) x := by
      change ∀ᶠ y in 𝓝 x, f (r x) ≤ f (r y)
      rw [hrx]
      exact ht.eventually hm
    have hdiff := (hf.hasFDerivWithinAt.comp_hasFDerivAt_of_eq x hd.hasFDerivAt
      hrS hrx.symm).differentiableAt
    have heq : f =ᶠ[𝓝[S] x] f ∘ r := by
      filter_upwards [hcover s (ho.mem_nhds h₀)] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      change f (X z) = f (X (P (X z - x)))
      rw [hinv z hz]
    have he : gapBaseGradient S f x = gapBaseGradient S (f ∘ r) x := by
      simp only [gapBaseGradient, gapTangentialGradient, gradientWithin,
        heq.fderivWithin_eq_of_mem hx]
    rw [he, higher_gradient_local hs hx hg hdiff]
    simp only [gradient, hmin.fderiv_eq_zero, map_zero, inner_zero_right, zero_smul, sub_zero]
  · simp only [gapBaseGradient, gapTangentialGradient, gradientWithin,
      fderivWithin_zero_of_not_differentiableWithinAt hf, map_zero, inner_zero_right,
      zero_smul, sub_zero]

end RemovableSingularityLean.OneSidedCurvature
