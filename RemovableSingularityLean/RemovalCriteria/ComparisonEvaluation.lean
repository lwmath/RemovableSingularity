/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Choose

/-!
# Coefficient evaluation on the closed disk

§3. A continuous first jet has compact image. A single radius
therefore controls the variation of the coefficient derivative around
every value of that jet. The mean value estimate gives differentiability
in the uniform norm, with pointwise action of the derivative.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

private theorem comparison_uniform {p : C(K, E)} (hp : ∀ y, ContDiffAt ℝ 1 f (p y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, ∀ z ∈ ball (p y) r,
      ContDiffAt ℝ 1 f z ∧ ‖fderiv ℝ f z - fderiv ℝ f (p y)‖ ≤ ε := by
  let P := fun (v : E) (y : K) => ContDiffAt ℝ 1 f (p y + v) ∧
    ‖fderiv ℝ f (p y + v) - fderiv ℝ f (p y)‖ ≤ ε
  have he : ∀ᶠ v in 𝓝 (0 : E), ∀ y ∈ univ, P v y := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := P) ?_
    intro y _
    have h₁ : Tendsto (fun z : E × K => p z.2) (𝓝 (0, y)) (𝓝 (p y)) :=
      (p.continuous.comp continuous_snd).tendsto _
    have h₂ : Tendsto (fun z : E × K => p z.2 + z.1) (𝓝 (0, y)) (𝓝 (p y)) := by
      simpa only [add_zero] using h₁.add (continuous_fst.tendsto ((0 : E), y))
    have hd := (hp y).continuousAt_fderiv one_ne_zero
    have h := ((hd.tendsto.comp h₂).sub (hd.tendsto.comp h₁)).norm
    rw [sub_self, norm_zero] at h
    exact (h₂.eventually ((hp y).eventually (by decide))).and
      (h.eventually (ge_mem_nhds hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, fun y z hz => ?_⟩
  have hv : z - p y ∈ ball 0 r := by
    rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
  simpa only [P, add_sub_cancel] using hball hv y (mem_univ _)

private theorem comparison_differential {p : C(K, E)} (hp : ∀ y, ContDiffAt ℝ 1 f (p y)) :
    ∃ L : C(K, E) →L[ℝ] C(K, ℝ), ∀ v y, L v y = fderiv ℝ f (p y) (v y) := by
  let A : C(K, E →L[ℝ] ℝ) :=
    ⟨fun y => fderiv ℝ f (p y), continuous_iff_continuousAt.mpr fun y =>
      ((hp y).continuousAt_fderiv one_ne_zero).comp p.continuous.continuousAt⟩
  let L : C(K, E) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun v => ⟨fun y => A y (v y), A.continuous.clm_apply v.continuous⟩
      map_add' := fun v w => ContinuousMap.ext fun y => map_add (A y) (v y) (w y)
      map_smul' := fun c v => ContinuousMap.ext fun y => map_smul (A y) c (v y) }
  have hb (v : C(K, E)) : ‖L v‖ ≤ ‖A‖ * ‖v‖ := by
    refine (ContinuousMap.norm_le (L v) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
      fun y => ?_
    exact ((A y).le_opNorm (v y)).trans (mul_le_mul (A.norm_coe_le_norm y)
      (v.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _))
  exact ⟨L.mkContinuous ‖A‖ hb, fun _ _ => rfl⟩

/-- Local coefficient substitution requires C¹ regularity only near
the image of the given continuous jet. -/
theorem comparison_evaluation_local (a : C(K, E)) (hf : ∀ y, ContDiffAt ℝ 1 f (a y)) :
    ∃ F : C(K, E) → C(K, ℝ), ContDiffAt ℝ 1 F a ∧
      ∀ᶠ g in 𝓝 a, ∀ y, F g y = f (g y) := by
  classical
  let U := {p : C(K, E) | ∀ y, ContDiffAt ℝ 1 f (p y)}
  have hopen : IsOpen U := by
    refine Metric.isOpen_iff.mpr fun p hp => ?_
    obtain ⟨r, hr, hb⟩ := comparison_uniform (p := p) (f := f) hp one_pos
    refine ⟨r, hr, fun q hq y => (hb y (q y) ?_).1⟩
    exact (ContinuousMap.dist_apply_le_dist y).trans_lt (show dist q p < r from hq)
  have ha : U ∈ 𝓝 a := hopen.mem_nhds hf
  let R : C(K, E) → C(K, E) := fun p => if p ∈ U then p else a
  have hR (p : C(K, E)) : ∀ y, ContDiffAt ℝ 1 f (R p y) := by
    by_cases h : p ∈ U
    · simpa only [R, ite_eq_left h] using (show ∀ y, ContDiffAt ℝ 1 f (p y) from h)
    · simpa only [R, ite_eq_right h] using hf
  let F : C(K, E) → C(K, ℝ) := fun p =>
    ⟨fun y => f (R p y), continuous_iff_continuousAt.mpr fun y =>
      (hR p y).continuousAt.comp (R p).continuous.continuousAt⟩
  have hF (p) (hp : p ∈ U) (y) : F p y = f (p y) := by
    change f (R p y) = _
    rw [show R p = p from ite_eq_left hp]
  choose D hD using fun p => comparison_differential (p := R p) (hR p)
  have hL (p) (hp : p ∈ U) (v) (y) : D p v y = fderiv ℝ f (p y) (v y) := by
    rw [hD, show R p = p from ite_eq_left hp]
  refine ⟨F, contDiffAt_one_iff.mpr ⟨D, U, ha, ?_, ?_⟩, ?_⟩
  · refine Metric.continuousOn_iff.mpr fun p hp ε hε => ?_
    obtain ⟨r, hr, hb⟩ := comparison_uniform (p := p) (f := f) hp (half_pos hε)
    refine ⟨r, hr, fun q hq hdist => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_)
      (half_lt_self hε)
    intro v
    refine (ContinuousMap.norm_le _ (mul_nonneg (half_pos hε).le (norm_nonneg _))).mpr fun y => ?_
    rw [sub_apply, ContinuousMap.sub_apply, hL q hq, hL p hp]
    have h := (hb y (q y) ((ContinuousMap.dist_apply_le_dist y).trans_lt hdist)).2
    exact ((fderiv ℝ f (q y) - fderiv ℝ f (p y)).le_of_opNorm_le h (v y)).trans
      (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm y) (half_pos hε).le)
  · intro p hp
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨r, hr, hb⟩ := comparison_uniform (p := p) (f := f) hp hε
    filter_upwards [hopen.mem_nhds hp, ball_mem_nhds p hr] with q hq hdist
    refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (q - p)))).mpr fun y => ?_
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hF q hq, hF p hp, hL p hp]
    have hqy : q y ∈ ball (p y) r :=
      (ContinuousMap.dist_apply_le_dist y).trans_lt (show dist q p < r from hdist)
    exact ((convex_ball (p y) r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hb y z hz).1.differentiableAt one_ne_zero)
      (fun z hz => (hb y z hz).2) (mem_ball_self hr) hqy).trans
      (mul_le_mul_of_nonneg_left ((q - p).norm_coe_le_norm y) hε.le)
  · filter_upwards [ha] with p hp
    exact hF p hp

end RemovableSingularityLean.RemovalCriteria
