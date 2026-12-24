/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Transport along a curve on a graph

§2. Given the continuous matrix of the transport equation along
one curve, solve the equation for the entire frame on the prescribed
interval. The time step of the local existence theorem is independent of
the size of the initial frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped NNReal Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At the join the two derivatives agree by the differential equation. -/
private theorem join_linear_solutions {A : ℝ → X →L[ℝ] X} {f g : ℝ → X}
    {a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t ∈ Icc b c, HasDerivAt g (A t (g t)) t) (heq : f b = g b) :
    ∀ t ∈ Icc a c, HasDerivAt (fun s => if s ≤ b then f s else g s)
      (A t (if t ≤ b then f t else g t)) t := by
  intro t ht
  rcases lt_trichotomy t b with h | rfl | h
  · rw [ite_eq_left h.le]
    refine (hf t ⟨ht.1, h.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [Iic_mem_nhds h] with s hs using ite_eq_left hs
  · rw [ite_eq_left le_rfl]
    refine HasDerivWithinAt.hasDerivAt (s := Iic t ∪ Ici t)
      (HasDerivWithinAt.union ?_ ?_) (by rw [Iic_union_Ici]; exact univ_mem)
    · exact (hf t ⟨ht.1, le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hs => ite_eq_left hs) le_rfl
    · rw [heq]
      refine (hg t ⟨le_rfl, ht.2⟩).hasDerivWithinAt.congr_of_mem ?_ le_rfl
      intro s hs
      rcases (mem_Ici.mp hs).eq_or_lt with rfl | h
      · exact (ite_eq_left le_rfl).trans heq
      · exact ite_eq_right h.not_ge
  · rw [ite_eq_right h.not_ge]
    refine (hg t ⟨h.le, ht.2⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs using ite_eq_right (mem_Ioi.mp hs).not_ge

/-- Iterate a common time step to cover any compact interval about zero. -/
private theorem extend_linear_solution {A : ℝ → X →L[ℝ] X} {d : ℝ} (hd : 0 < d)
    (step : ∀ c : ℝ, ∀ x : X, ∃ f : ℝ → X, f c = x ∧
      ∀ t ∈ Icc (c - d) (c + d), HasDerivAt f (A t (f t)) t)
    (T : ℝ) (x : X) :
    ∃ f : ℝ → X, f 0 = x ∧ ∀ t ∈ Icc (-T) T, HasDerivAt f (A t (f t)) t := by
  have aux (n : ℕ) : ∃ f : ℝ → X, f 0 = x ∧
      ∀ t ∈ Icc (-(d + n * d)) (d + n * d), HasDerivAt f (A t (f t)) t := by
    induction n with
    | zero => simpa using step 0 x
    | succ n ih =>
      obtain ⟨f, hf, h⟩ := ih
      let r := d + n * d
      have hr : 0 < r := add_pos_of_pos_of_nonneg hd (mul_nonneg (Nat.cast_nonneg _) hd.le)
      obtain ⟨g, hg, hgl⟩ := step (-r) (f (-r))
      obtain ⟨k, hk, hkr⟩ := step r (f r)
      have left := join_linear_solutions
        (fun t (ht : t ∈ Icc (-r - d) (-r)) => hgl t ⟨ht.1, ht.2.trans (by linarith)⟩) h hg
      have eq : (if r ≤ -r then g r else f r) = k r := by
        rw [ite_eq_right (not_le.mpr (by linarith)), hk]
      have both := join_linear_solutions left
        (fun t (ht : t ∈ Icc r (r + d)) => hkr t ⟨le_trans (by linarith) ht.1, ht.2⟩) eq
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, neg_add_rev, add_comm (-d),
        ← sub_eq_add_neg]
      refine ⟨_, ?_, both⟩
      change (if 0 ≤ r then (if 0 ≤ -r then g 0 else f 0) else k 0) = x
      rw [ite_eq_left hr.le, ite_eq_right (not_le.mpr (neg_lt_zero.mpr hr)), hf]
  obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
  have he : T ≤ d + n * d := ((div_lt_iff₀ hd).mp hn).le.trans (le_add_of_nonneg_left hd.le)
  obtain ⟨f, hf, h⟩ := aux n
  exact ⟨f, hf, fun t ht => h t (Icc_subset_Icc (neg_le_neg he) he ht)⟩

/-- Uniform local existence. The initial ball has radius ‖x‖ and the
solution ball twice that radius, so the step need only depend on K. -/
private theorem linear_solution_step [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hbound : ∀ t, ‖A t‖ ≤ K) :
    ∃ d : ℝ, 0 < d ∧ ∀ c : ℝ, ∀ x : X, ∃ f : ℝ → X, f c = x ∧
      ∀ t ∈ Icc (c - d) (c + d), HasDerivAt f (A t (f t)) t := by
  let d := (4 * (K : ℝ))⁻¹
  have hd : 0 < d := inv_pos.mpr (mul_pos (by norm_num) hK)
  refine ⟨d, hd, fun c x => ?_⟩
  let t₀ : Icc (c - 2 * d) (c + 2 * d) := ⟨c, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof (fun t y => A t y) t₀ 0 (2 * ‖x‖₊) ‖x‖₊ (K * (2 * ‖x‖₊)) K := by
    constructor
    · exact fun t _ => ((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ K from hbound t)).lipschitzOnWith
    · exact fun y _ => (hA.clm_apply continuous_const).continuousOn
    · intro t _ y hy
      rw [mem_closedBall, dist_zero_right] at hy
      rw [NNReal.coe_mul]
      exact ((A t).le_opNorm y).trans
        (mul_le_mul (hbound t) hy (norm_nonneg _) K.coe_nonneg)
    · simp only [t₀, add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_mul,
        NNReal.coe_two, coe_nnNorm]
      have h : 4 * (K : ℝ) * d = 1 := mul_inv_cancel₀ (by positivity)
      apply le_of_eq
      calc
        _ = (4 * (K : ℝ) * d) * ‖x‖ := by ring
        _ = _ := by rw [h]; ring
  obtain ⟨f, hx, hf⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (show x ∈ closedBall (0 : X) (‖x‖₊ : ℝ) by simp)
  refine ⟨f, hx, fun t ht => ?_⟩
  have h : t ∈ Ioo (c - 2 * d) (c + 2 * d) := by
    constructor <;> linarith [ht.1, ht.2]
  exact (hf t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)

/-- Solve a time-dependent linear equation on any symmetric compact interval.
Clamping the time argument provides ordinary derivatives at the endpoints. -/
theorem exists_linear_solution_on_Icc [CompleteSpace X] {T : ℝ} {A : ℝ → X →L[ℝ] X}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc (-T) T)) (x : X) :
    ∃ f : ℝ → X, f 0 = x ∧ ∀ t ∈ Icc (-T) T, HasDerivAt f (A t (f t)) t := by
  let h := (neg_nonpos.mpr hT).trans hT
  let B : ℝ → X →L[ℝ] X := fun s => A (projIcc (-T) T h s)
  have hc : Continuous B := hA.domRestrict.comp continuous_projIcc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨max C 1, zero_le_one.trans (le_max_right _ _)⟩
  have hK : 0 < (K : ℝ) := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (s : ℝ) : ‖B s‖ ≤ K :=
    (hC _ (projIcc (-T) T h s).property).trans (le_max_left _ _)
  obtain ⟨d, hd, step⟩ := linear_solution_step hc hK hbound
  obtain ⟨f, hx, hf⟩ := extend_linear_solution hd step T x
  exact ⟨f, hx, fun t ht => by simpa only [B, projIcc_of_mem h ht] using hf t ht⟩

/-- Solve the transport equation for a whole frame. The domain of the
initial frame can differ from the state space of the equation. -/
theorem exists_graph_transport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {A : ℝ → E →L[ℝ] E} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc (-T) T))
    (P₀ : F →L[ℝ] E) :
    ∃ P : ℝ → F →L[ℝ] E, P 0 = P₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt P ((A t).comp (P t)) t :=
  exists_linear_solution_on_Icc hT
    ((ContinuousLinearMap.compL ℝ F E E).continuous.comp_continuousOn hA) P₀

end RemovableSingularityLean.LocalGeometry
