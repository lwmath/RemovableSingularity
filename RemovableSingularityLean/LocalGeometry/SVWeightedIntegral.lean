/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaCommuteSum
public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integrability of localized divergence terms

§2. The C¹ fluxes and normal yield a continuous
commutator on the closed disk. This supplies integrability as
well as the zero integral used to sum the localized identities.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {r : ℝ}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

private theorem sv_deriv_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Plane → V}
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (v : Plane) :
    ContinuousOn (fun x => D f x v) K := by
  intro x hx
  have h := (hc x hx).fderiv_right (m := 0) (by decide)
  exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt

theorem sv_weighted_divergence {V : Fin 2 → Fin 2 → Plane → E3 →L[ℝ] ℝ}
    {G : Fin 2 → Plane → ℝ} {N : Plane → E3} {R : Plane → ℝ}
    (hV : ∀ j i, (∀ x ∈ K, ContDiffAt ℝ 1 (V j i) x) ∧
      HasCompactSupport (V j i) ∧ tsupport (V j i) ⊆ Disk)
    (hG : ∀ j, (∀ x ∈ K, ContDiffAt ℝ 1 (G j) x) ∧
      HasCompactSupport (G j) ∧ tsupport (G j) ⊆ Disk)
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (he : ∀ x ∈ Disk, (∑ j, (D (G j) x (b j) + ∑ i,
      (D (V j i) x (b j) (D N x (b i)) - D (V j i) x (b i) (D N x (b j))))) = R x) :
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  let C := fun j i x =>
    D (V j i) x (b j) (D N x (b i)) - D (V j i) x (b i) (D N x (b j))
  let H := fun x => ∑ j, (D (G j) x (b j) + ∑ i, C j i x)
  have hc : ContinuousOn H K := by
    refine continuousOn_finsetSum _ fun j _ =>
      (sv_deriv_continuous (hG j).1 (b j)).add (continuousOn_finsetSum _ fun i _ => ?_)
    have hv := sv_deriv_continuous (hV j i).1
    have hn := sv_deriv_continuous hN
    exact ((hv (b j)).clm_apply (hn (b i))).sub ((hv (b i)).clm_apply (hn (b j)))
  have hi : IntegrableOn H Disk :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine ⟨hi.congr_fun he measurableSet_ball, ?_⟩
  have hz : (∫ _x in Disk, (0 : ℝ)) = ∫ x in Disk, R x :=
    jo_commute_sum hV hG hN integrableOn_zero fun x hx => by rw [he x hx, sub_zero]
  rw [integral_zero] at hz
  exact hz.symm

end RemovableSingularityLean.LocalGeometry
