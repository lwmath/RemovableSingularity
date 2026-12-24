/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.LocalGeometry.SVLipContinuous

/-!
# Surface continuity of the Jacobi coefficients

§2. The reciprocal traces in each disk are continuous
even with pointwise orthonormal frames. Compose with the inverse
coordinate maps on relatively open neighborhoods of the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {M : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ} {f : E3 → Fin 2 → E3}
local notation "a" => svShape M N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)

private theorem sv_continuous_on_chart {T : Type*} [TopologicalSpace T] (g : E3 → T)
    (p : SVPatch M N) {x : Plane} (hx : x ∈ ball 0 p.r)
    (hc : ContinuousOn (g ∘ p.X) (ball 0 p.r)) : ContinuousWithinAt g M (p.X x) := by
  have hd : ContinuousAt (g ∘ p.X) (p.Q (p.X x)) := by
    rw [p.hinv x (ball_subset_closedBall hx)]
    exact hc.continuousAt (isOpen_ball.mem_nhds hx)
  obtain ⟨hm,ho⟩ := sv_patch_mem p hx
  refine (hd.comp p.hQ.continuous.continuousAt).continuousWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ hm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds ho)]
    with y hy hy'
  obtain ⟨z, hz, rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,hy'⟩
  simp only [Function.comp_apply, p.hinv z (ball_subset_closedBall hz)]

/-- Patchwise trace continuity gives intrinsic continuity on the surface. -/
theorem sv_continuity (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hreg : ∀ y ∈ M, ContDiffAt ℝ 3 (Function.uncurry F) (y,N y))
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0) :
    ContinuousOn (fun y => joP F (y,N y)) M ∧ ContinuousOn q M ∧ ContinuousOn σ M := by
  have h (y) (hy : y ∈ M) : ContinuousWithinAt (fun z => joP F (z,N z)) M y ∧
      ContinuousWithinAt q M y ∧ ContinuousWithinAt σ M y := by
    obtain ⟨p,hp⟩ := hcov y hy
    obtain ⟨x, hx, rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,hp⟩
    have hc := sv_coefficients_continuous (s := ball 0 p.r)
      (F := F) (X := p.X) (N := N ∘ p.X) (A := a ∘ p.X) (f := f ∘ p.X)
      (fun z hz => p.hc z (ball_subset_closedBall hz))
      (fun z hz => p.hi z (ball_subset_closedBall hz))
      (fun z hz => p.hN z (ball_subset_closedBall hz))
      (fun z hz => p.hn z (ball_subset_closedBall hz))
      (fun z hz i => p.ht z (ball_subset_closedBall hz) (b i))
      (fun z hz => hreg _ (sv_patch_mem p hz).1)
      (fun z hz => by
        obtain ⟨-,hs,hz',hf,ht,-⟩ := hdata _ (sv_patch_mem p hz).1
        exact ⟨fun i => sv_shape_chart p hz (b i),hs,hz',hf,ht⟩)
    obtain ⟨-, -, hP, hq, hσ⟩ := hc
    exact ⟨sv_continuous_on_chart (fun z => joP F (z,N z)) p hx hP,
      sv_continuous_on_chart q p hx hq, sv_continuous_on_chart σ p hx hσ⟩
  exact ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2.1, fun y hy => (h y hy).2.2⟩

end RemovableSingularityLean.LocalGeometry
