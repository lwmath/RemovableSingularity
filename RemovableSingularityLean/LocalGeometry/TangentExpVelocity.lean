/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import Mathlib.Analysis.ODE.Basic
import RemovableSingularityLean.LocalGeometry.TangentFlowBounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing short geodesics on a tangent graph

§2. Project the ambient velocity difference onto
the tangent plane of the first geodesic. Both accelerations are normal,
so this comparison only requires a bound on the Hessian of the graph. The derivative of the projected
difference contains the slope difference times one vertical acceleration
and the vertical velocity difference times one slope derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "I" => Icc (0 : ℝ) 1

/-- Vertical acceleration and the cancellation of its tangential projection. -/
private theorem graph_acceleration_components (p q : Dual) (v : E) :
    let a := q v / (1 + ‖p‖ ^ 2)
    q v + p (-graphConnection p q v) = a ∧
      toDual ℝ E (-graphConnection p q v) = -(a • p) := by
  intro a
  have he : p ((toDual ℝ E).symm p) = ‖p‖ ^ 2 := by
    rw [← toDual_symm_apply, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  constructor
  · simp only [graphConnection, ContinuousLinearMap.smulRight_apply, map_neg, map_smul,
      smul_eq_mul, he, a]
    field_simp
    ring
  · simp only [graphConnection, ContinuousLinearMap.smulRight_apply, map_neg, map_smul,
      LinearIsometryEquiv.apply_symm_apply, a, div_eq_mul_inv, mul_smul]

variable {u : E → ℝ} {z y : ℝ → E × E} {t : ℝ}

private theorem graph_velocity_derivatives
    (hu : ContDiffAt ℝ 2 u (z t).1)
    (hz : HasDerivWithinAt z (graphSpray u (z t)) I t) :
    let p := fun s => fderiv ℝ u (z s).1
    let q := fderiv ℝ (fderiv ℝ u) (z t).1 (z t).2
    let a := q (z t).2 / (1 + ‖p t‖ ^ 2)
    HasDerivWithinAt p q I t ∧
    HasDerivWithinAt (fun s => p s (z s).2) a I t ∧
    HasDerivWithinAt (fun s => toDual ℝ E (z s).2) (-(a • p t)) I t := by
  intro p q a
  have hx : HasDerivWithinAt (fun s => (z s).1) (z t).2 I t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hv : HasDerivWithinAt (fun s => (z s).2) (-graphConnection (p t) q (z t).2) I t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hp : HasDerivWithinAt p q I t :=
    ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivWithinAt t hx
  obtain ⟨hb, hd⟩ := graph_acceleration_components (p t) q (z t).2
  exact ⟨hp, (hp.clm_apply hv).congr_deriv hb,
    ((toDual ℝ E).hasFDerivAt.comp_hasDerivWithinAt t hv).congr_deriv hd⟩

private theorem projected_velocity_derivative
    (hu : ContDiffAt ℝ 2 u (z t).1) (hu' : ContDiffAt ℝ 2 u (y t).1)
    (hz : HasDerivWithinAt z (graphSpray u (z t)) I t)
    (hy : HasDerivWithinAt y (graphSpray u (y t)) I t) :
    let p := fun s => fderiv ℝ u (z s).1
    let p' := fun s => fderiv ℝ u (y s).1
    let q := fderiv ℝ (fderiv ℝ u) (z t).1 (z t).2
    let q' := fderiv ℝ (fderiv ℝ u) (y t).1 (y t).2
    let a' := q' (y t).2 / (1 + ‖p' t‖ ^ 2)
    let b := fun s => p s (z s).2 - p' s (y s).2
    HasDerivWithinAt (fun s => toDual ℝ E ((z s).2 - (y s).2) + b s • p s)
      (b t • q - a' • (p t - p' t)) I t := by
  intro p p' q q' a' b
  obtain ⟨hp, hb, hv⟩ := graph_velocity_derivatives hu hz
  obtain ⟨_, hb', hv'⟩ := graph_velocity_derivatives hu' hy
  simp only [map_sub]
  refine ((hv.sub hv').add ((hb.sub hb').smul hp)).congr_deriv ?_
  simp only [Pi.sub_apply, b, sub_smul, smul_sub]
  abel

/-- If the maximum coordinate velocity discrepancy is D then the extra term
from projecting the velocity is at most 2 (r H)² D. The derivative of the
projected discrepancy costs another 3 (r H)² D. -/
private theorem norm_velocity_sub_le_of_projected {V : ℝ → E} {p q p' : ℝ → Dual}
    {a b : ℝ → ℝ} {D H r : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (h0 : p 0 = 0)
    (hd : ∀ s ∈ I, HasDerivWithinAt (fun x => toDual ℝ E (V x) + b x • p x)
      (b s • q s - a s • (p s - p' s)) I s)
    (hb : ∀ s ∈ I, ‖p s‖ ≤ H * r ∧ ‖p s - p' s‖ ≤ H * D ∧
      ‖q s‖ ≤ H * r ∧ ‖a s‖ ≤ H * r * r ∧ ‖b s‖ ≤ 2 * r * H * D)
    (ht : t ∈ I) :
    ‖V t - V 0‖ ≤ 5 * (r * H) ^ 2 * D := by
  have he (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖b s • q s - a s • (p s - p' s)‖ ≤ 3 * (r * H) ^ 2 * D := by
    obtain ⟨_, hp, hq, ha, hb'⟩ := hb s (Ico_subset_Icc_self hs)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc
      _ ≤ (2 * r * H * D) * (H * r) + (H * r * r) * (H * D) := by gcongr
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd he t ht
  simp only [h0, smul_zero, add_zero, sub_zero, add_sub_right_comm, ← map_sub] at h
  obtain ⟨hp, _, _, _, hb'⟩ := hb t ht
  rw [← (toDual ℝ E).norm_map (V t - V 0)]
  have heq : toDual ℝ E (V t - V 0) =
      toDual ℝ E (V t - V 0) + b t • p t - b t • p t := (add_sub_cancel_right _ _).symm
  calc
    _ ≤ ‖toDual ℝ E (V t - V 0) + b t • p t‖ + ‖b t • p t‖ :=
      (congrArg norm heq).trans_le (norm_sub_le _ _)
    _ ≤ 3 * (r * H) ^ 2 * D * 1 + (2 * r * H * D) * (H * r) := by
      rw [norm_smul]
      exact add_le_add (h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
        (mul_le_mul hb' hp (norm_nonneg _) (by positivity))
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
private theorem norm_vertical_velocity_sub_le {p p' : Dual} {v w : E} {r H D : ℝ}
    (hr : 0 ≤ r) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hp : ‖p‖ ≤ H * r) (hdp : ‖p - p'‖ ≤ H * D) (hw : ‖w‖ ≤ r) (hv : ‖v - w‖ ≤ D) :
    ‖p v - p' w‖ ≤ 2 * r * H * D := by
  calc
    _ = ‖p (v - w) + (p - p') w‖ := by rw [map_sub, sub_apply, sub_add_sub_cancel]
    _ ≤ ‖p‖ * ‖v - w‖ + ‖p - p'‖ * ‖w‖ :=
      (norm_add_le _ _).trans (add_le_add (p.le_opNorm _) ((p - p').le_opNorm _))
    _ ≤ H * r * D + H * D * r := by gcongr
    _ = _ := by ring

variable {v w : E} {r H R : ℝ}

/-- Coordinate position differences differentiate to velocity differences on the segment. -/
theorem hasDerivWithinAt_graph_position_sub
    (hz : HasDerivWithinAt z (graphSpray u (z t)) I t)
    (hy : HasDerivWithinAt y (graphSpray u (y t)) I t) :
    HasDerivWithinAt (fun s => (z s).1 - (y s).1) ((z t).2 - (y t).2) I t :=
  ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hz).sub
    ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hy)

/-- Before imposing any smallness, compare velocity increments in terms
of an upper bound D on the difference of the two coordinate velocities. -/
theorem norm_sub_graph_velocity_sub_le_of_bound
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (h0 : fderiv ℝ u 0 = 0)
    (hh : ∀ x ∈ ball 0 R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H)
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hz : z 0 = (0, v) ∧ IsIntegralCurveOn z (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z s).1 ∈ ball 0 R)
    (hy : y 0 = (0, w) ∧ IsIntegralCurveOn y (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (y s).1 ∈ ball 0 R)
    {D : ℝ} (hd : ∀ s ∈ I, ‖(z s).2 - (y s).2‖ ≤ D) (ht : t ∈ I) :
    ‖((z t).2 - (y t).2) - (v - w)‖ ≤ 5 * (r * H) ^ 2 * D := by
  let p := fun s => fderiv ℝ u (z s).1
  let p' := fun s => fderiv ℝ u (y s).1
  let q := fun s => fderiv ℝ (fderiv ℝ u) (z s).1 (z s).2
  let q' := fun s => fderiv ℝ (fderiv ℝ u) (y s).1 (y s).2
  let b := fun s => p s (z s).2 - p' s (y s).2
  let a := fun s => q' s (y s).2 / (1 + ‖p' s‖ ^ 2)
  have hD := (norm_nonneg _).trans (hd t ht)
  have hr := (norm_nonneg _).trans hv
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ u) (z t).1)).trans (hh _ (hz.2.2 t ht))
  have hlip {x x' : E} (hx : x ∈ ball 0 R) (hx' : x' ∈ ball 0 R) :
      ‖fderiv ℝ u x - fderiv ℝ u x'‖ ≤ H * ‖x - x'‖ :=
    (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun _ h => ((hu.contDiffAt (isOpen_ball.mem_nhds h)).fderiv_right
        (m := 1) (by decide)).differentiableAt one_ne_zero) hh hx' hx
  have hz0 : (0 : E) ∈ ball 0 R := by
    simpa only [hz.1] using hz.2.2 0 (left_mem_Icc.mpr zero_le_one)
  have hV : (z 0).2 - (y 0).2 = v - w := by rw [hz.1, hy.1]
  rw [← hV]
  refine norm_velocity_sub_le_of_projected
    (V := fun s => (z s).2 - (y s).2) (p := p) (p' := p') (q := q) (b := b) (a := a)
    hr hH hD (by simp only [p, hz.1, h0]) ?_ ?_ ht
  · intro s hs
    exact projected_velocity_derivative (hu.contDiffAt (isOpen_ball.mem_nhds (hz.2.2 s hs)))
      (hu.contDiffAt (isOpen_ball.mem_nhds (hy.2.2 s hs))) (hz.2.1 s hs) (hy.2.1 s hs)
  intro s hs
  obtain ⟨hv', hx⟩ := tangent_graph_flow_bounds isOpen_ball hu h0 hz.1 hz.2.1 hz.2.2 hs
  have hw' := (tangent_graph_flow_bounds isOpen_ball hu h0 hy.1 hy.2.1 hy.2.2 hs).1.trans hw
  have hp : ‖p s‖ ≤ H * r := by
    have h := hlip (hz.2.2 s hs) hz0
    rw [h0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (hx.trans ((mul_le_of_le_one_right (norm_nonneg _) hs.2).trans hv)) hH)
  have hdp : ‖p s - p' s‖ ≤ H * D := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => hasDerivWithinAt_graph_position_sub (hz.2.1 x hx) (hy.2.1 x hx))
      (fun x hx => hd x (Ico_subset_Icc_self hx)) s hs
    simp only [hz.1, hy.1, sub_zero] at h
    exact (hlip (hz.2.2 s hs) (hy.2.2 s hs)).trans
      (mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_right hD hs.2)) hH)
  have hq {x v' : E} (hx : x ∈ ball 0 R) (hv' : ‖v'‖ ≤ r) :
      ‖fderiv ℝ (fderiv ℝ u) x v'‖ ≤ H * r :=
    ((fderiv ℝ (fderiv ℝ u) x).le_opNorm _).trans
      (mul_le_mul (hh x hx) hv' (norm_nonneg _) hH)
  refine ⟨hp, hdp, hq (hz.2.2 s hs) (hv'.trans hv), ?_,
    norm_vertical_velocity_sub_le hr hH hD hp hdp hw' (hd s hs)⟩
  unfold a
  rw [norm_div, Real.norm_eq_abs (1 + _), abs_of_pos (by positivity)]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
    (((q' s).le_opNorm _).trans (mul_le_mul (hq (hy.2.2 s hs) hw') hw'
      (norm_nonneg _) (by positivity)))

end RemovableSingularityLean.LocalGeometry
