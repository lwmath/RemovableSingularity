/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideWall
public import RemovableSingularityLean.OneSidedCurvature.TubeSidePlanar

/-!
# One-sided estimate for a planar reference function

§4. The stationary reference is the image
of the disk, and the height is the vertical coordinate minus the
given function of the orthogonal projection. The two planar
Harnack estimates remain explicit premises. Fix the numerical bounds
including the interior margin before the integrand, plane or graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

open RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_disk_uniform (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {b r A Δ : ℝ} (hb₀ : 0 < b) (hr : 0 < r) (hA : 0 < A) (hΔ : 0 < Δ) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ δ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
    ∀ {s : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {p q : Plane} {e : E3} {u : Plane → ℝ},
    dist q p + r + Δ ≤ s → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    (∀ z ∈ ball p s, ContDiffAt ℝ 2 u z) →
    (∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1) →
    (∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L) →
    let P := i.toContinuousLinearMap.adjoint
    let h := fun x => ⟪e,x⟫ - u (P x)
    let S₀ := (fun z => i z + u z • e) '' ball p s
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    let V := U ∩ {y | 0 < h y}
    U ⊆ ball 0 (1/4) → stationary F S₀ U →
    ∀ {S : Set E3} {τ : ℝ},
      embedded_surface S → proper_in S V → stationary F S V → stable F S V →
      (∀ R ∈ Ioo (0 : ℝ) s, ∀ x ∈ closure S, P x ∈ closedBall p R → h x ≠ 0) →
      τ ∈ Ioc (0 : ℝ) t → μ S ≤ E (τ ^ (-b)) →
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (s γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (δ s γ ε).val → tubeWallSmall (v - v₀) s.val γ.val ε.val := by
  obtain ⟨t,ht,d,hdr,C,hC,δ,hreg⟩ :=
    tube_side_wall hN hW hΛ hl hL hb₀ hr hA hΔ
  refine ⟨t,ht,d,hdr,C,hC,δ,?_⟩
  intro F hb hh hf hell hu₃
    s i p q e u hrs he hi hw hd hm P h S₀ U V
  obtain ⟨heq,hgraph,hw',hd',hm'⟩ := tube_side_planar hA he hi hw hd hm
  have H := hreg hb hh hf hell hu₃ hrs he hi hw' hd' hm'
  dsimp only at H
  rw [heq,hgraph] at H
  exact H

theorem tube_side_disk (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {F : E3 → E3 → ℝ} {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    (hu₃ : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    {b r s A : ℝ} (hb₀ : 0 < b) (hr : 0 < r) (hA : 0 < A)
    {i : Plane →ₗᵢ[ℝ] E3} {p q : Plane} {e : E3} {u : Plane → ℝ}
    (hrs : dist q p + r < s) (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hd : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1)
    (hm : ∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L) :
    let P := i.toContinuousLinearMap.adjoint
    let h := fun x => ⟪e,x⟫ - u (P x)
    let S₀ := (fun z => i z + u z • e) '' ball p s
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    let V := U ∩ {y | 0 < h y}
    U ⊆ ball 0 (1/4) → stationary F S₀ U →
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ δ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {S : Set E3} {τ : ℝ},
      embedded_surface S → proper_in S V → stationary F S V → stable F S V →
      (∀ R ∈ Ioo (0 : ℝ) s, ∀ x ∈ closure S, P x ∈ closedBall p R → h x ≠ 0) →
      τ ∈ Ioc (0 : ℝ) t → μ S ≤ E (τ ^ (-b)) →
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (s γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (δ s γ ε).val → tubeWallSmall (v - v₀) s.val γ.val ε.val := by
  intro P h S₀ U V hu href
  obtain ⟨t,ht,d,hdr,C,hC,δ,hreg⟩ :=
    tube_side_disk_uniform hN hW hΛ hl hL hb₀ hr hA (sub_pos.mpr hrs)
  exact ⟨t,ht,d,hdr,C,hC,δ,
    hreg hb hh hf hell hu₃ (by rw [add_sub_cancel] : dist q p + r + (s - (dist q p + r)) ≤ s)
      he hi hw hd hm hu href⟩

end RemovableSingularityLean.OneSidedCurvature
