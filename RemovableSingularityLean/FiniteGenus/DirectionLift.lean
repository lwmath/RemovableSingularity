/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionProjection
public import RemovableSingularityLean.FiniteGenus.DirectionClassical
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-!
# Lifting the direction family at zero scale

§3. After writing the scale as a square, pull the
height back by the moving frame. The projected point stays inside
the half disk near the base parameters. At zero scale the lifted
height is the label itself throughout this neighborhood.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "P" => (E3 × E3) × ℝ
local notation "Q" => E3 × ℝ × ℝ

/-- Joint regularity of the planar height and its gradient gives joint
regularity of the lifted height and its ambient spatial differential. -/
theorem direction_lift {n x : E3} {t : ℝ} {i : E3 → (Plane →L[ℝ] E3)}
    {j : Plane →ₗᵢ[ℝ] E3} {u : Q → C(K, ℝ)}
    (hi : ContDiffAt ℝ 1 i n) (hij : i n = j.toContinuousLinearMap)
    (hx : ‖x‖ ≤ 1 / 4) (hz : ∀ᶠ d in 𝓝 n, ∀ s : ℝ, u (d, 0, s) = ContinuousMap.const K s) :
    let v := fun p : Q => diskValue (u (p.1, p.2.1 ^ 2, p.2.2))
    let a : Q := (n, 0, t)
    let f := fun z : ℝ × P => v (z.2.1.2, z.1, z.2.2) ((i z.2.1.2).adjoint z.2.1.1)
    let q : P := ((x, n), t)
    (∀ b : Plane, ‖b‖ < 1 / 2 → ContDiffAt ℝ 1 (Function.uncurry v) (a, b) ∧
      ContDiffAt ℝ 1 (Function.uncurry (fun p => gradient (v p))) (a, b)) →
    ContDiffAt ℝ 1 f (0, q) ∧
    ContDiffAt ℝ 1 (fun z : ℝ × P => diskSpatial (fun p => f (z.1, p)) z.2) (0, q) ∧
    ∀ᶠ p in 𝓝 q, f (0, p) = p.2 := by
  intro v a f q h
  have hL : ‖(i n).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map, hij]
    exact j.norm_toContinuousLinearMap_le
  have hb : ‖(i n).adjoint x‖ < 1 / 2 := by
    have hbound := (i n).adjoint.le_of_opNorm_le hL x
    rw [one_mul] at hbound
    exact (hbound.trans hx).trans_lt (by norm_num)
  obtain ⟨hu, hg⟩ := h _ hb
  have hd : ∀ᶠ z : Q × Plane in 𝓝 (a, (i n).adjoint x),
      HasFDerivAt (v z.1) (innerSL ℝ (gradient (v z.1) z.2)) z.2 := by
    filter_upwards [hu.eventually (by decide)] with z hz
    have hs : DifferentiableAt ℝ (v z.1) z.2 :=
      (hz.differentiableAt one_ne_zero).comp z.2 (f := fun y => (z.1, y))
        ((differentiableAt_const z.1).prodMk differentiableAt_id)
    exact hs.hasGradientAt.hasFDerivAt
  obtain ⟨hf, hD⟩ := direction_projection i v (fun p => gradient (v p)) (0, q) hi hu hg hd
  refine ⟨hf, hD, ?_⟩
  have hc : ContinuousAt (fun p : P => (i p.1.2).adjoint p.1.1) q := by
    have hA : ContinuousAt (fun p : P => (i p.1.2).adjoint) q :=
      ContinuousLinearMap.adjoint.continuous.continuousAt.comp
        (hi.continuousAt.comp continuousAt_fst.snd)
    exact hA.clm_apply continuousAt_fst.fst
  have hb' : (i n).adjoint x ∈ ball (0 : Plane) 1 :=
    mem_ball_zero_iff.mpr (hb.trans (by norm_num))
  filter_upwards [continuousAt_fst.snd.eventually hz,
    hc.eventually (isOpen_ball.mem_nhds hb')] with p hp hy
  change diskValue (u (p.1.2, (0 : ℝ) ^ 2, p.2)) ((i p.1.2).adjoint p.1.1) = p.2
  rw [zero_pow (by decide : 2 ≠ 0), hp p.2]
  simp only [diskValue, dite_eq_left (ball_subset_closedBall hy), ContinuousMap.const_apply]

end RemovableSingularityLean.FiniteGenus
