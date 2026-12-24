/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffChart
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet

/-!
# Intrinsic corrected fields for the affine equation

§4. The reference evaluation uses the vertical foot.
There is no chart, tangent frame or test function in the definition
of the corrected pair. This allows comparison on overlaps.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "Data" => Args × (E3 × E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ}

open Filter Topology
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Flux and source before subtracting the reference terms. -/
@[expose] noncomputable def tubeAffValue (F : E3 → E3 → ℝ) (e t : E3) (w : E3 → ℝ)
    (x n : E3) (A : Shape) : (E3 →L[ℝ] ℝ) × ℝ :=
  let c := fun j y => ⟪b₃ j,svProj (leafNormal (graphHeight e w) y) t⟫
  ∑ j, tubeAffModel F (b₃ j) (c j x) (gradient (c j) x) A (x,n)

/-- The fields in the projected component equation at a signed normal and shape. -/
@[expose] noncomputable def tubeAffFields (F : E3 → E3 → ℝ) (e t : E3) (w : E3 → ℝ)
    (x n : E3) (A : Shape) : (E3 →L[ℝ] ℝ) × ℝ :=
  let h := graphHeight e w
  let y := x + (-h x) • e
  let N := leafNormal h y
  let lam := ‖gradient h y‖
  let P := tubeAffValue F e t w x n A
  let Q := tubeAffValue F e t w y N (tubeReference e w y)
  let Y := lam • svProj N ((toDual ℝ E3).symm Q.1)
  (P.1 - toDual ℝ E3 (tubeLiftFlux n e Y), P.2 - ⟪n,e⟫ * (lam * Q.2))

theorem tube_aff_value {X N m : Plane → E3} {x : Plane}
    {A : Plane → Shape} {f : Plane → Fin 2 → E3} {e t : E3} {w : E3 → ℝ} {M : ℝ}
    {U : Set E3} (F : E3 → E3 → ℝ) (he : ‖e‖ = 1) (ht : ‖t‖ = 1)
    (hw : ∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e))
    (hl : ∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1)
    (hm : ∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ M) (hx : X x ∈ U)
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (hT : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hf : Orthonormal ℝ (f x)) (htan : ∀ i, ⟪N x,f x i⟫ = 0)
    (hA : A x (N x) = 0) (hN : m =ᶠ[𝓝 x] leafNormal (graphHeight e w) ∘ X) :
    tubeAffValue F e t w (X x) (N x) (A x) =
      (tubeChartZ F X N m t x,tubeChartG F X N m A f t x) :=
  (tube_aff_chart F t hc hi hn hT hf htan hA hN fun j =>
    (tube_aff_coeff he hw hl hm hx ((b₃).orthonormal.1 j) ht).1.differentiableAt one_ne_zero).symm

theorem tube_aff_fields_chart {U : Set E3} {e t : E3} {w : E3 → ℝ} {M : ℝ}
    {X N m X₀ : Plane → E3} {A : Plane → Shape} {f f₀ : Plane → Fin 2 → E3} {x y : Plane}
    (F : E3 → E3 → ℝ) (he : ‖e‖ = 1) (ht : ‖t‖ = 1)
    (hw : ∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e))
    (hl : ∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1)
    (hm : ∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ M)
    (hx : X x ∈ U) (hy : X₀ y ∈ U)
    (hfoot : X₀ y = X x + (-graphHeight e w (X x)) • e)
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (hT : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hf : Orthonormal ℝ (f x)) (htan : ∀ i, ⟪N x,f x i⟫ = 0)
    (hA : A x (N x) = 0) (hN : m =ᶠ[𝓝 x] leafNormal (graphHeight e w) ∘ X) :
    let h := graphHeight e w
    let N₀ := leafNormal h ∘ X₀
    let A₀ := fun z => (D (leafNormal h) (X₀ z)).comp (svProj (N₀ z))
    let W := tubeChartZ F X₀ N₀ N₀ t y
    let g := tubeChartG F X₀ N₀ N₀ A₀ f₀ t y
    let lam := ‖gradient h (X₀ y)‖
    let Y := lam • svProj (N₀ y) ((toDual ℝ E3).symm W)
    ContDiffAt ℝ 2 X₀ y → Function.Injective (D X₀ y) → ‖N₀ y‖ = 1 →
    (∀ i, ⟪N₀ y,D X₀ y (b i)⟫ = 0) → Orthonormal ℝ (f₀ y) →
    (∀ i, ⟪N₀ y,f₀ y i⟫ = 0) → A₀ y (N₀ y) = 0 →
    tubeAffFields F e t w (X x) (N x) (A x) =
      (tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e Y),
        tubeChartG F X N m A f t x - ⟪N x,e⟫ * (lam * g)) := by
  intro h N₀ A₀ W g lam Y hc₀ hi₀ hn₀ ht₀ hf₀ htf₀ hz₀
  have hp := tube_aff_value F he ht hw hl hm hx hc hi hn hT hf htan hA hN
  have hq := tube_aff_value (X := X₀) (N := N₀) (m := N₀) (A := A₀) (f := f₀) (x := y)
    F he ht hw hl hm hy hc₀ hi₀ hn₀ ht₀ hf₀ htf₀ hz₀ .rfl
  have heq : A₀ y = tubeReference e w (X₀ y) := rfl
  rw [heq] at hq
  unfold tubeAffFields
  have hn' : N₀ y = leafNormal (graphHeight e w) (X₀ y) := rfl
  dsimp only
  rw [← hfoot,← hn',hp,hq]

end RemovableSingularityLean.OneSidedCurvature
