/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
public import RemovableSingularityLean.LocalGeometry.LogGapTangential

/-!
# Oriented patches for compact tests crossing chart boundaries

§2. These data describe one regular coordinate disk
inside an oriented surface M. The projection is only required to
invert the parametrization on the closed disk. Neither stability
nor a curvature equation is part of the patch data.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}

/-- Local coordinates and a chosen C¹ unit normal along the patch. -/
structure SVPatch (M : Set E3) (N : E3 → E3) where
  r : ℝ
  X : Plane → E3
  Q : E3 → Plane
  O : Set E3
  ho : IsOpen O
  hiso : M ∩ O = X '' ball 0 r
  hmem : ∀ x ∈ closedBall 0 r, X x ∈ M
  hQ : ContDiff ℝ 1 Q
  hinv : ∀ x ∈ closedBall 0 r, Q (X x) = x
  hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x
  hi : ∀ x ∈ closedBall 0 r, Function.Injective (D X x)
  hN : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 (N ∘ X) x
  hn : ∀ x ∈ closedBall 0 r, ‖N (X x)‖ = 1
  ht : ∀ x ∈ closedBall 0 r, ∀ v, ⟪N (X x), D X x v⟫ = 0

theorem sv_patch_inj (p : SVPatch M N) : InjOn p.X (closedBall 0 p.r) :=
  fun a ha c hc h => (p.hinv a ha).symm.trans ((congrArg p.Q h).trans (p.hinv c hc))

theorem sv_patch_mem (p : SVPatch M N) {x : Plane} (hx : x ∈ ball 0 p.r) :
    p.X x ∈ M ∩ p.O := by rw [p.hiso]; exact mem_image_of_mem _ hx

/-- Value and tangential differential for a scalar test on M. -/
@[expose] noncomputable def svJet (M : Set E3) (N : E3 → E3) (u : E3 → ℝ) (y : E3) :
    ℝ × E3 := (u y, gapTangentialGradient M (N y) u y)

end RemovableSingularityLean.LocalGeometry
