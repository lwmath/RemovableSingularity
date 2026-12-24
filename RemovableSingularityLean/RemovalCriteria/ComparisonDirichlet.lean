/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.NormNum

/-!
# Dirichlet data for the comparison equation

Use continuous representatives for the value and gradient, with the
Hessian specified by distributional differentiation in the open disk.
DIR-L4 v1 in docs/CLASSICAL-INPUTS.md is an explicit classical premise.
Its constant is chosen separately for each frozen matrix.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : Plane) 1
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

@[expose] noncomputable def diskVolume : Measure K :=
  Measure.comap ((↑) : K → Plane) (volume.restrict B)

instance : IsFiniteMeasure diskVolume := by
  constructor
  unfold diskVolume
  apply lt_of_le_of_lt (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet)
  rw [Measure.restrict_apply' measurableSet_ball]
  exact (measure_mono Set.inter_subset_right).trans_lt (measure_ball_lt_top)

local notation "L" => Lp ℝ 4 diskVolume

@[expose] noncomputable def diskValue (u : C(K, ℝ)) (y : Plane) : ℝ := by
  classical
  exact if h : y ∈ K then u ⟨y,h⟩ else 0

@[expose] def diskJet (u : C(K, ℝ)) (v : C(K, Plane)) (w : Fin 2 → Fin 2 → L) : Prop :=
  (∀ y : K, ‖y.val‖ < 1 → HasFDerivAt (diskValue u) (innerSL ℝ (v y)) y.val) ∧
  ∀ j k (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    (∫ y : K, w j k y * φ y.val ∂diskVolume) =
      -(∫ y : K, (v y) k * fderiv ℝ φ y.val (e₂ j) ∂diskVolume)

@[expose] def diskDirichletL4 : Prop :=
  ∀ (D : Matrix (Fin 2) (Fin 2) ℝ) (l : ℝ), 0 < l → (∀ j k, D j k = D k j) →
    (∀ y : Plane, l * ‖y‖ ^ 2 ≤ ∑ j, ∑ k, D j k * y j * y k) →
    ∃ (U : L →L[ℝ] C(K, ℝ)) (V : L →L[ℝ] C(K, Plane))
      (H : Fin 2 → Fin 2 → L →L[ℝ] L) (C : ℝ), 0 ≤ C ∧ ∀ x : L,
      (∑ j, ∑ k, D j k • H j k x) = x ∧
      (∀ y : K, ‖y.val‖ = 1 → U x y = 0) ∧
      diskJet (U x) (V x) (fun j k => H j k x) ∧
      ∀ y z : K, ‖V x y - V x z‖ ≤ C * ‖x‖ * Real.sqrt (dist y z)

end RemovableSingularityLean.RemovalCriteria
