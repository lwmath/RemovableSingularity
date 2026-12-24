/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherStationaryFlux

/-!
# Graph representatives of the logarithmic gradient and angular flux

§4. Keep the actual centered tensor and its planar weak
partials together on the larger disk. On the smaller disk the inverse
projection specifies the two ambient fields unambiguously.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry Filter Topology RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {F : E3 → E3 → ℝ} {S : Set E3}

structure HigherFluxChart (F : E3 → E3 → ℝ) (S : Set E3) where
  x : E3
  X : Plane → E3
  N : Plane → E3
  Q : E3 →L[ℝ] Plane
  E : Fin 2 → Plane → E3
  T : Plane → Mat
  dT : Plane → Fin 2 → Mat
  r : ℝ
  R : ℝ
  hr : 0 < r
  hrR : r < R
  center : X 0 = x
  tensor : ∀ y, T y = higherTensor (frameHessian (F (X y)) (N y) (fun i => E i y))
    (higherChartShape Q N E y) (mixedNormalTrace F (X y) (N y))
  graph : ∀ y ∈ B R, ContDiffAt ℝ 2 X y ∧ ContDiffAt ℝ 1 N y ∧ ‖N y‖ = 1 ∧
    (∀ v, ⟪N y,D X y v⟫ = 0) ∧ X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
    (∀ u ∈ 𝓝 y, X '' u ∈ 𝓝[S] (X y)) ∧ (∀ i, ContDiffAt ℝ 1 (E i) y) ∧
    Orthonormal ℝ (fun i => E i y) ∧ (∀ i, ⟪N y,E i y⟫ = 0) ∧
    T y = !![T y 0 0, T y 0 1; T y 0 1, -T y 0 0] ∧
    higherV (T y) = higherSurfaceV F S (X y) ∧
    (∀ i, D X y (Q (E i y)) = E i y)
  cont : ∀ i j, ContinuousOn (fun y => T y i j) (B R)
  weak : ∀ k i j, MemLp (fun y => dT y k i j) 4 (μ R) ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ y in B R, dT y k i j * φ y) = -(∫ y in B R, T y i j * D φ y (e k))

namespace HigherFluxChart

variable (A : HigherFluxChart F S)

@[expose] noncomputable def O : Set E3 := interior (Sᶜ ∪ A.X '' B A.r)

@[expose] noncomputable def L (z : E3) : E3 :=
  let y := A.Q (z - A.x)
  higherLift A.Q A.E y (higherLog (A.T y 0 0) (A.T y 0 1) (higherV (A.T y))
    (fun k => A.dT y k 0 0) (fun k => A.dT y k 0 1))

@[expose] noncomputable def Y (z : E3) : E3 :=
  let y := A.Q (z - A.x)
  let a := A.T y 0 0
  let b := A.T y 0 1
  higherTurn A.Q A.E y (higherAngular a b (higherV (A.T y))
    ((fun k => A.dT y k 0 0) - (2*b) • higherSpin A.E y)
    ((fun k => A.dT y k 0 1) + (2*a) • higherSpin A.E y))

theorem image : S ∩ A.O = A.X '' B A.r := by
  refine Subset.antisymm (fun _ hz => (interior_subset hz.2).resolve_left
    (fun h => h hz.1)) ?_
  rintro _ ⟨y,hy,rfl⟩
  have hh := A.graph y (ball_subset_ball A.hrR.le hy)
  refine ⟨hh.2.2.2.2.1.1, mem_interior_iff_mem_nhds.mpr ?_⟩
  have ho := hh.2.2.2.2.2.2.1 _ (isOpen_ball.mem_nhds hy)
  obtain ⟨u,hu,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ho
  exact mem_of_superset hu (fun z hz => or_iff_not_imp_left.mpr fun h =>
    hs ⟨hz,not_not.mp h⟩)

theorem mem : A.x ∈ A.O := by
  have h : A.x ∈ A.X '' B A.r := ⟨0,mem_ball_self A.hr,A.center⟩
  rw [← A.image] at h
  exact h.2

end HigherFluxChart

end RemovableSingularityLean.OneSidedCurvature
