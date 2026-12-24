/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabInterior
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabSheets
import RemovableSingularityLean.OneSidedCurvature.TubeSlabScalar
import Mathlib.Tactic.NormNum

/-!
# Ordered sheets with uniform interior estimates

§4. Apply the bounded-slope estimate
to every member of the same ordered family. The scalar functions
are on the unit disk in units of its physical radius. The constant
is independent of the number of sheets and the separation between
them.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

open Metric RemovalCriteria InnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

theorem tube_slab_regular {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    {r m γ : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hm : 1 < m) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∀ (S : Set E3), embedded_surface S → ∀ U : Set E3, IsOpen U → U ⊆ Ω → stationary F S U →
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R : ℝ} {e : E3} {w : E3 → ℝ},
    S ⊆ U → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    (∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
    (∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
    R ∈ Ioc (0 : ℝ) 1 → surfaceMeasure E3 S < ⊤ →
    let P := i.toContinuousLinearMap.adjoint
    let D := ball p R
    let G := {y ∈ S | tubeTilt S e w y < 1 / 8}
    let A := {x ∈ S | P x = p}
    {x ∈ S | P x ∈ D} ⊆ tubeSlabWhole G P D →
    A.Finite ∧ ∃ u : E3 → Plane → E3,
      (∀ a ∈ A, u a p = a) ∧
      (∀ a ∈ A, ∀ y ∈ D, u a y ∈ S ∧ P (u a y) = y ∧
        ContDiffAt ℝ 2 (u a) y ∧ ‖fderiv ℝ (u a) y‖ ≤ 2 ∧ u a '' D ∈ 𝓝[S] (u a y)) ∧
      (∀ y ∈ D, ∀ x ∈ S, P x = y → ∃! a, a ∈ A ∧ u a y = x) ∧
      (∀ a ∈ A, ∀ b ∈ A, ⟪e,a⟫ < ⟪e,b⟫ → ∀ y ∈ D, ⟪e,u a y⟫ < ⟪e,u b y⟫) ∧
      ∀ a ∈ A, ∃ v : Plane → ℝ,
      (∀ y ∈ ball 0 1, i p + R • (i y + v y • e) = u a (p + R • y)) ∧
      (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2) ∧
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal m
      let U := fun x => v x - v 0
      let P := fun j x => fderiv ℝ v x (basis j)
      let H := fun i j x => fderiv ℝ (fderiv ℝ v) x (basis i) (basis j)
      let T := fderiv ℝ (fderiv ℝ v)
      ∃ g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ,
        MemLp U q μ ∧ (∀ i j k, MemLp (P j) q μ ∧ MemLp (H i j) q μ ∧ MemLp (g i j k) q μ) ∧
        (∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i j k, (∫ x in B, P j x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (basis j)) ∧
            (∫ x in B, H i j x * φ x) = -(∫ x in B, P j x * fderiv ℝ φ x (basis i)) ∧
            (∫ x in B, g i j k x * φ x) = -(∫ x in B, H i j x * fderiv ℝ φ x (basis k))) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ C * dist x y ^ γ) ∧
        lpNorm U q μ + (∑ j, lpNorm (P j) q μ) + (∑ i, ∑ j, lpNorm (H i j) q μ) +
          (∑ i, ∑ j, ∑ k, lpNorm (g i j k) q μ) +
          (⨆ x : B, |U x|) + (⨆ x : B, ‖fderiv ℝ v x‖) + (⨆ x : B, ‖T x‖) +
          (⨆ x : B, ⨆ y : B, ‖T x - T y‖ / dist (x : Plane) y ^ γ) ≤ C := by
  obtain ⟨C,hC,hest⟩ := tube_slab_interior hl hL 2 hr hr' hm hγ hγ'
  refine ⟨C,hC,?_⟩
  intro F hlow hh hf hder hell S hs U ho hU hst i p R e w hsub he hi hw hd hR hμ P D G A hwhole
  obtain ⟨hfin,u,hu,hreg,hcov,hord⟩ := tube_slab_sheets hs he hi hw hd hR.1 hμ hwhole
  refine ⟨hfin,u,hu,hreg,hcov,hord,?_⟩
  intro a ha
  obtain ⟨v,hc,hv,hg,heq⟩ := tube_slab_scalar he hi hR.1 (hreg a ha)
  refine ⟨v,heq,fun y hy => ⟨hc y hy,hv y hy⟩,?_⟩
  exact hest F hlow hh hf hder hell S hs U ho hU hst (i p) e R i v hR.1 hR.2 he
    (fun z => (hi _).mpr ⟨z,rfl⟩) hc hv (fun y hy => hsub (hg y hy).1) hg


end RemovableSingularityLean.OneSidedCurvature
