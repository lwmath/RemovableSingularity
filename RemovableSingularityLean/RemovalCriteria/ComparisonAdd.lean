/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonDirichlet
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# Addition of comparison disk data

The classical first derivative and the distributional second derivatives
add on the open disk. For the latter, use the almost everywhere addition
law for the L⁴ representatives and integrability of both test pairings.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : Plane) 1
local notation "L" => Lp ℝ 4 diskVolume
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Add disk data and their weak Hessians component by component. -/
theorem diskJet.add {u u' : C(K, ℝ)} {v v' : C(K, Plane)} {w w' : Fin 2 → Fin 2 → L}
    (h : diskJet u v w) (h' : diskJet u' v' w') :
    diskJet (u + u') (v + v') (fun j k => w j k + w' j k) := by
  constructor
  · intro y hy
    have hu : diskValue (u + u') = diskValue u + diskValue u' := by
      funext z
      by_cases hz : z ∈ K <;> simp [diskValue, hz]
    rw [hu, ContinuousMap.add_apply, map_add]
    exact (h.1 y hy).add (h'.1 y hy)
  · intro j k φ hφ hc hs
    have hL (f : L) : Integrable (fun y : K => f y * φ y.val) diskVolume := by
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
      exact ((Lp.memLp f).integrable (by norm_num)).mul_bdd
        (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun y => hC y.val)
    have hR (g : C(K, Plane)) :
        Integrable (fun y : K => (g y) k * fderiv ℝ φ y.val (e₂ j)) diskVolume := by
      have hv : Continuous (fun y : K => (g y) k) := (PiLp.continuous_apply _ _ k).comp g.continuous
      have hd : Continuous (fun y : K => fderiv ℝ φ y.val (e₂ j)) :=
        ((hφ.continuous_fderiv (by simp)).comp continuous_subtype_val).clm_apply continuous_const
      exact (hv.mul hd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : (∫ y : K, (w j k + w' j k : L) y * φ y.val ∂diskVolume) =
        ∫ y : K, w j k y * φ y.val + w' j k y * φ y.val ∂diskVolume := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (w j k) (w' j k)] with y hy
      rw [hy, Pi.add_apply, add_mul]
    rw [he, integral_add (hL _) (hL _), h.2 j k φ hφ hc hs, h'.2 j k φ hφ hc hs,
      ← neg_add, ← integral_add (hR v) (hR v')]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (add_mul _ _ _).symm

/-- A constant height has zero gradient and zero weak Hessian in the open disk. -/
theorem diskJet_const (t : ℝ) :
    diskJet (ContinuousMap.const K t) 0 (fun _ _ => 0) := by
  constructor
  · intro y hy
    rw [ContinuousMap.zero_apply, map_zero]
    refine (hasFDerivAt_const t y.val).congr_of_eventuallyEq ?_
    have hb : y.val ∈ B := mem_ball_zero_iff.mpr hy
    filter_upwards [isOpen_ball.mem_nhds hb] with z hz
    simp [diskValue, ball_subset_closedBall hz]
  · intro j k φ _ _ _
    have hz : (∫ y : K, (0 : L) y * φ y.val ∂diskVolume) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 4) (μ := diskVolume)] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    rw [hz]
    change 0 = -(∫ y : K, (0 : ℝ) * fderiv ℝ φ y.val (e₂ j) ∂diskVolume)
    simp

end RemovableSingularityLean.RemovalCriteria
