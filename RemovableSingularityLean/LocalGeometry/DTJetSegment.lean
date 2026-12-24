/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetPair
public import RemovableSingularityLean.LocalGeometry.DTJetAverage
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# The lower order covector on the segment of jets

§2. The segment stays in the chart and preserves the slope
bound. Enlarge only the slope cap by one for the local derivative
bound, so jets at the cap need no one-sided differentiability.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

local notation "Jet" => ℝ × Plane
local notation "Hess" => Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {F : E3 → E3 → ℝ} {q n : E3} {t : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
  {y : Plane} {T : Hess} {p : Jet}

theorem dt_segment {L M H : ℝ} (hM : 0 < M) (hL : 0 < L) (hH : 0 < H)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hU : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L)
    (ht : 0 < t) (ht' : t ≤ 1) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hT : ‖T‖ ≤ H) {r : Jet}
    (hp : (dtArguments q n t i y p).1 ∈ Ω) (hr : (dtArguments q n t i y r).1 ∈ Ω)
    (hp' : ‖p.2‖ ≤ M) (hr' : ‖r.2‖ ≤ M) :
    let f := dtResidual F q n t i y T
    f r - f p = dtAverage f p r (r - p) ∧ ‖dtAverage f p r‖ ≤
      (3 * ((1 + (M + 1)) * L) * (1 + 4 * H)) := by
  intro f
  apply dt_average
  intro s hs
  let Z := dtArguments q n t i y
  let z := p + s • (r - p)
  have he : (Z z).1 = (Z p).1 + s • ((Z r).1 - (Z p).1) := by
    have hz1 : z.1 = p.1 + s * (r.1 - p.1) := rfl
    simp only [Z, dtArguments, hz1]
    module
  have hz : (Z z).1 ∈ Ω := he.symm ▸ (convex_ball _ _).add_smul_sub_mem hp hr hs
  have hz' : ‖z.2‖ ≤ M := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0 : Plane) M).add_smul_sub_mem (mem_closedBall_zero_iff.mpr hp')
      (mem_closedBall_zero_iff.mpr hr') hs)
  refine ⟨(dt_residual_regular (dt_jet_regular hn hi hf hz) T).1,
    norm_fderiv_le_of_lip' ℝ (by positivity) ?_⟩
  have hc : ContinuousAt (fun a => (Z a).1) z :=
    (dt_arguments_smooth q n t i y).continuous.continuousAt.fst
  have hb : ∀ᶠ a : Jet in 𝓝 z, ‖a.2‖ < M + 1 :=
    (continuousAt_snd.norm.eventually (gt_mem_nhds (hz'.trans_lt (lt_add_one M))))
  filter_upwards [hc.eventually (isOpen_ball.mem_nhds hz), hb] with a ha ha'
  rw [Real.norm_eq_abs]
  exact dt_residual_lipschitz (by positivity) hL hh hf hU ht ht' hn hi hT a z ha hz
    ha'.le (hz'.trans (le_add_of_nonneg_right zero_le_one))

end RemovableSingularityLean.LocalGeometry
