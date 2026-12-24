/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteRegular
public import RemovableSingularityLean.FiniteGenus.ProjectedField
import RemovableSingularityLean.FiniteGenus.Superlevel
import RemovableSingularityLean.RemovalCriteria.WhiteLiftVelocity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Vanishing radial normal component

§3. The support function squared minus ε times the radius
squared has a maximum on the filled window. Away from the puncture
one can move inwards and strictly increase the difference, even on the
rim. This gives the angle estimate without a choice of orientation
or a global parametrization by the radial flow.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {x : E3} {R ε : ℝ} {f : E3 → ℝ}

private theorem support_sq_equation (hs : embedded_surface S)
    (hf : defines_surface_at 2 f S x) :
    ∀ᶠ y in 𝓝 x, y ∈ S →
      ‖y - surfaceProjection hs y y‖ ^ 2 = ⟪y, gapLocalNormal f y⟫ ^ 2 := by
  filter_upwards [gap_local_normal_eventually hf] with y hy hys
  obtain ⟨φ, hφ⟩ := normal_chart_of_equation hys hy.2.2.1 hy.2.1 hy.2.2.2
  rw [hφ.project hs, sub_sub_cancel, norm_smul, hy.2.1, mul_one, Real.norm_eq_abs, sq_abs]

private theorem support_inward {u v : ℝ → ℝ} {a b : ℝ}
    (hu : HasDerivAt u a 0) (hv : HasDerivAt v b 0) (ha : 0 < a) (hb : b < 0) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), u t < u 0 ∧ v 0 < v t := by
  filter_upwards [hu.tendsto_slope_zero_left.eventually (lt_mem_nhds ha),
    hv.tendsto_slope_zero_left.eventually (gt_mem_nhds hb), self_mem_nhdsWithin] with t ht ht' hn
  simp only [zero_add, smul_eq_mul] at ht ht'
  have hi : t⁻¹ < 0 := by
    rw [← one_div]
    exact div_neg_of_pos_of_neg one_pos hn
  exact ⟨sub_neg.mp ((mul_pos_iff.mp ht).resolve_left (fun h => hi.not_gt h.1)).2,
    sub_pos.mp ((mul_neg_iff.mp ht').resolve_left (fun h => hi.not_gt h.1)).2⟩

private theorem support_no_max (hs : embedded_surface S)
    (hx : x ∈ S ∩ closedBall (0 : E3) R)
    (hne : x ∉ surface_critical S 0 R f₀)
    (hcurv : ‖x‖ * gapBaseCurvature S x < ε) :
    ∃ y ∈ S ∩ closedBall (0 : E3) R,
      ‖x - surfaceProjection hs x x‖ ^ 2 - ε * ‖x‖ ^ 2 <
      ‖y - surfaceProjection hs y y‖ ^ 2 - ε * ‖y‖ ^ 2 := by
  obtain ⟨f, hf⟩ := hs x hx.1
  let N := gapLocalNormal f
  obtain ⟨hc, hn, _, hker⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨φ, h⟩ := normal_chart_of_equation hx.1 hf hn hker
  let v := x - ⟪x, N x⟫ • N x
  have hv : fderiv ℝ f x v = 0 := by
    apply (hker _).mpr
    change ⟪N x, x - ⟪x, N x⟫ • N x⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖N x‖ = 1 from hn, one_pow, mul_one, real_inner_comm, sub_self]
  have hnv : ⟪N x, v⟫ = 0 := (hker _).mp hv
  have hv0 : v ≠ 0 := by
    intro he
    apply hne
    refine ⟨hx, f, hf, fun w hw => ?_⟩
    have hu := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 : ℝ)⁻¹
    simp only [div_eq_inv_mul]
    rw [hu.fderiv]
    have heq : ⟪x, w⟫ = 0 := by
      conv_lhs => lhs; rw [show x = ⟪x, N x⟫ • N x from sub_eq_zero.mp he]
      rw [real_inner_smul_left, show ⟪N x, w⟫ = 0 from (hker w).mp hw, mul_zero]
    simp [two_smul, heq]
  have hxv : ⟪x, v⟫ = ‖v‖ ^ 2 := by
    have he : ⟪v, v⟫ = ⟪x, v⟫ := by
      conv_lhs => lhs; change x - ⟪x, N x⟫ • N x
      rw [inner_sub_left, real_inner_smul_left, hnv, mul_zero, sub_zero]
    exact he.symm.trans (real_inner_self_eq_norm_sq v)
  obtain ⟨a, ha⟩ := (h.tangent hf v).mp hv
  let γ := fun t : ℝ => φ (t • a)
  have he : γ 0 = x := by simp [γ, h.2.1]
  have ht : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have hd : HasDerivAt γ v 0 := by
    have hc' := (h.2.2.1.differentiableAt (by norm_num)).hasFDerivAt
    have ht' : HasFDerivAt φ (fderiv ℝ φ 0) ((fun t : ℝ => t • a) 0) := by simpa using hc'
    rw [← ha]
    exact ht'.comp_hasDerivAt 0 ht
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := by
    have ht' : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using ht.continuousAt.tendsto
    exact ht'.eventually h.2.2.2.1
  let w := fderiv ℝ N x v
  have hN : HasDerivAt (N ∘ γ) w 0 := by
    have hN' : HasFDerivAt N (fderiv ℝ N x) (γ 0) := by
      rw [he]
      exact (hc.differentiableAt one_ne_zero).hasFDerivAt
    exact hN'.comp_hasDerivAt 0 hd
  have hnw : ⟪N x, w⟫ = 0 := by
    have hunit : (fun t => ‖(N ∘ γ) t‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      have ht' : Tendsto γ (𝓝 0) (𝓝 x) := he ▸ hd.continuousAt
      filter_upwards [ht'.eventually (gap_local_normal_eventually hf)] with t h'
      exact (congrArg (· ^ 2) h'.2.1).trans (one_pow _)
    have hz := (hN.norm_sq.congr_of_eventuallyEq hunit.symm).unique (hasDerivAt_const _ _)
    rw [Function.comp_apply, he] at hz
    linarith
  have hxw : ⟪x, w⟫ = ⟪v, w⟫ := by
    conv_rhs => lhs; change x - ⟪x, N x⟫ • N x
    rw [inner_sub_left, real_inner_smul_left, hnw, mul_zero, sub_zero]
  have hvpos := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hlt : ⟪x, N x⟫ * ⟪x, w⟫ < ε * ‖v‖ ^ 2 := by
    rw [hxw]
    have hb : |⟪x, N x⟫| ≤ ‖x‖ := by
      simpa only [show ‖N x‖ = 1 from hn, mul_one] using abs_real_inner_le_norm x (N x)
    calc
      _ ≤ |⟪x, N x⟫ * ⟪v, w⟫| := le_abs_self _
      _ ≤ ‖x‖ * (‖v‖ * (gapBaseCurvature S x * ‖v‖)) := by
        rw [abs_mul]
        exact mul_le_mul hb ((abs_real_inner_le_norm v w).trans
          (mul_le_mul_of_nonneg_left (norm_normal_deriv_le_curvature hs hx.1 hf hv)
            (norm_nonneg v))) (abs_nonneg _) (norm_nonneg _)
      _ = ‖x‖ * gapBaseCurvature S x * ‖v‖ ^ 2 := by ring
      _ < _ := mul_lt_mul_of_pos_right hcurv hvpos
  have hsq := hd.norm_sq
  have hdiff := ((hd.inner ℝ hN).pow 2).sub (hsq.const_mul ε)
  have ha' : 0 < 2 * ⟪γ 0, v⟫ := by rw [he, hxv]; positivity
  have hi := support_inward hsq hdiff ha' (by
    simp only [Function.comp_apply, he, Nat.cast_ofNat, Nat.reduceSub, pow_one, hxv,
      show ⟪v, N x⟫ = 0 by rw [real_inner_comm, hnv], add_zero]
    linarith)
  have hf' : Tendsto γ (𝓝 0) (𝓝 x) := he ▸ hd.continuousAt
  obtain ⟨t, ⟨htu, htv⟩, hts, hte⟩ := (hi.and ((hm.and
    (hf'.eventually (support_sq_equation hs hf))).filter_mono nhdsWithin_le_nhds)).exists
  simp only [Pi.sub_apply, Pi.pow_apply, Function.comp_apply, he] at htu htv
  refine ⟨γ t, ⟨hts, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp htu).le.trans
      (mem_closedBall_zero_iff.mp hx.2)
  · rw [(support_sq_equation hs hf).self_of_nhds hx.1, hte hts]
    exact htv

private theorem support_sq_continuous (hs : embedded_surface S) :
    ContinuousOn (fun y => ‖y - surfaceProjection hs y y‖ ^ 2) (insert 0 S) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    rw [ContinuousWithinAt, map_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have ht : Tendsto (fun y : E3 => ‖y‖ ^ 2) (𝓝[insert 0 S] 0) (𝓝 0) := by
      have h : Continuous (fun y : E3 => ‖y‖ ^ 2) := by fun_prop
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (h.continuousWithinAt (s := insert (0 : E3) S) (x := 0)).tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall (fun _ => sq_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rcases hy with he | hy
      · simp [he]
      obtain ⟨f, hf⟩ := hs y hy
      rw [(support_sq_equation hs hf).self_of_nhds hy, ← sq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
      simpa only [(gap_local_normal_eventually hf).self_of_nhds.2.1, mul_one]
        using abs_real_inner_le_norm y (gapLocalNormal f y)
  have hy : x ∈ S := Or.resolve_left hx hx0
  obtain ⟨f, hf⟩ := hs x hy
  have hc := (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt
  have ht := (continuousAt_id.inner (𝕜 := ℝ) hc).pow 2
  apply ht.continuousWithinAt.congr_of_eventuallyEq _ ((support_sq_equation hs hf).self_of_nhds hy)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx0),
    mem_nhdsWithin_of_mem_nhds (support_sq_equation hs hf)] with y hys hn he
  exact he (Or.resolve_left hys hn)

/-- On a critical-point-free window the squared normal fraction is
bounded by any strict upper bound for the radius times curvature. -/
theorem white_support_window (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : R < 1)
    (hz : surface_critical S 0 R f₀ = ∅)
    (hcurv : ∀ x ∈ S ∩ closedBall (0 : E3) R, ‖x‖ * gapBaseCurvature S x < ε) :
    ∀ x ∈ S ∩ closedBall (0 : E3) R,
      ‖x - surfaceProjection hs x x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  let W := insert (0 : E3) (S ∩ closedBall (0 : E3) R)
  let H := fun x => ‖x - surfaceProjection hs x x‖ ^ 2 - ε * ‖x‖ ^ 2
  have hc : ContinuousOn H W :=
    ((support_sq_continuous hs).mono (insert_subset_insert inter_subset_left)).sub
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨z, hz', hmax⟩ := (compact_filled_window hp hR).exists_isMaxOn
    (show W.Nonempty from ⟨0, Or.inl rfl⟩) hc
  rcases hz' with he | hzs
  · intro x hx
    have h : H x ≤ H z := hmax (Or.inr hx)
    rw [he, show H 0 = 0 by simp [H]] at h
    exact sub_nonpos.mp h
  · have hn : z ∉ surface_critical S 0 R f₀ := by simp [hz]
    obtain ⟨y, hy, hlt⟩ := support_no_max hs hzs hn (hcurv z hzs)
    exact (hlt.not_ge (hmax (show y ∈ W from Or.inr hy))).elim

/-- The two angle limits of §3. The tangential projection divided
by radius has norm tending to one. The second limit is uniform in
both choices of unit normal, with no global choice of normal. -/
theorem white_radial_angle (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    Tendsto (fun x => ‖surfaceProjection hs x x‖ / ‖x‖) (𝓝[S] 0) (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[S] 0,
      ∀ n φ, normal_chart S x n φ → |⟪x, n⟫| / ‖x‖ < ε := by
  obtain ⟨d, _, hd, _, _, _, _, r, hr, hrd, hz, _⟩ := white_radial_window hs hp hdec
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in 𝓝[S] 0,
      ‖x - surfaceProjection hs x x‖ < ε * ‖x‖ := by
    obtain ⟨b, hb, hbound⟩ := Metric.mem_nhdsWithin_iff.mp
      (hdec.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε))))
    obtain ⟨s, hs0, hs'⟩ := exists_between (lt_min hr hb)
    obtain ⟨hsr, hsb⟩ := lt_min_iff.mp hs'
    have hz' : surface_critical S 0 s f₀ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hx' : x ∈ surface_critical S 0 r f₀ :=
        ⟨⟨hx.1.1, closedBall_subset_closedBall hsr.le hx.1.2⟩, hx.2⟩
      simp [hz] at hx'
    have hu := white_support_window hs hp (hsr.trans (hrd.trans hd)) hz'
      (ε := (ε / 2) ^ 2) (fun _ hx => hbound ⟨closedBall_subset_ball hsb hx.2, hx.1⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : E3) hs0)] with x hx hxs
    have hx0 := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
    have h := hu x ⟨hx, ball_subset_closedBall hxs⟩
    rw [← mul_pow] at h
    exact ((sq_le_sq₀ (norm_nonneg _) (mul_pos (half_pos hε) hx0).le).mp h).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hx0)
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, he ε hε] with x hx h
    have hx0 := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
    rw [Real.dist_eq, div_sub_one hx0.ne', abs_div, abs_of_pos hx0, div_lt_iff₀ hx0,
      abs_sub_comm]
    exact (abs_norm_sub_norm_le x (surfaceProjection hs x x)).trans_lt h
  · intro ε hε
    filter_upwards [self_mem_nhdsWithin, he ε hε] with x hx h n φ hφ
    rw [hφ.project hs, sub_sub_cancel, norm_smul, hφ.1, mul_one, Real.norm_eq_abs] at h
    exact (div_lt_iff₀ (norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2))).mpr h

end RemovableSingularityLean.RemovalCriteria
