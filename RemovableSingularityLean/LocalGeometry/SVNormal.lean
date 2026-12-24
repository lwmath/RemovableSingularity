/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOProjection
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.NormNum

/-!
# Measurable normal realizing a prescribed graph orientation

§2. A unit normal on the patch can be used in the
ambient flow formula without assuming a global continuous normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
variable {S W : Set E3} {Q : E3 → Plane} {r l : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

theorem sv_normal (hs : embedded_surface S)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hQ : ContDiff ℝ 1 Q) (hinv : ∀ x ∈ K, Q (X x) = x)
    (ho : IsOpen W) (hiso : S ∩ W = X '' U) :
    ∃ ν : E3 → E3, Measurable ν ∧ (∀ y ∈ S, euclideanUnitNormal S y (ν y)) ∧
      ∀ x ∈ U, ν (X x) = N x := by
  classical
  have hx (y) (hy : y ∈ U) : X y ∈ S ∩ W := hiso.symm ▸ mem_image_of_mem X hy
  have hm := (measurableSet_gap_surface hs).inter ho.measurableSet
  have hC : ContinuousOn (N ∘ Q) (S ∩ W) := by
    rw [hiso]
    rintro _ ⟨y, hy, rfl⟩
    have hh : ContDiffAt ℝ 1 N (Q (X y)) := by
      rw [hinv y (ball_subset_closedBall hy)]
      exact hN _ (ball_subset_closedBall hy)
    exact (hh.comp _ hQ.contDiffAt).continuousAt.continuousWithinAt
  obtain ⟨m, hm', _, hv⟩ := exists_measurable_unit_normal hs
  let V := S ∩ W
  let ν := V.piecewise (V.piecewise (N ∘ Q) (fun _ => 0)) m
  have he (y) (hy : y ∈ U) : ν (X y) = N y := by
    have h : X y ∈ V := hx y hy
    simp only [ν, piecewise_eq_of_mem _ _ _ h, Function.comp_apply,
      hinv y (ball_subset_closedBall hy)]
  refine ⟨ν, (hC.measurable_piecewise (g := fun _ => 0) continuousOn_const hm).piecewise
    hm hm', ?_, he⟩
  intro z hz
  by_cases hz' : z ∈ V
  · obtain ⟨y, hy, rfl⟩ := (show z ∈ X '' U by rw [← hiso]; exact hz')
    rw [he _ hy]
    have h := ball_subset_closedBall hy
    obtain ⟨φ, hφ⟩ := jo_patch_chart (X := X) hs
      ((isOpen_ball.eventually_mem hy).mono fun a ha => (hx a ha).1)
      (hc y h) (hi y h) (hn y h) (ht y h)
    obtain ⟨f, hf⟩ := hs _ hz
    refine ⟨hn _ h, f, ⟨hf.1.of_le (by norm_num), hf.2⟩, ?_⟩
    intro v hv'
    obtain ⟨a, ha⟩ := (hφ.tangent hf v).mp hv'
    obtain ⟨i, hi', he'⟩ := hφ.2.2.2.2.2.1
    exact (he' v).mpr ⟨a, (hi' a).symm.trans ha⟩
  · rw [show ν z = m z from piecewise_eq_of_notMem _ _ _ hz']
    exact hv _ hz

end RemovableSingularityLean.LocalGeometry
