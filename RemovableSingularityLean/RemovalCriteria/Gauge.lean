/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ShiftedConvexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The frozen Wulff gauge

At a fixed Euclidean position, take the maximum in §3 and derive
the two first-order identities and uniqueness in §3. At a
maximizer the supporting linear form touches the homogeneous integrand on the
entire ray. Compactness and uniqueness suffice to differentiate the maximum.
The smooth inverse and the bound on the derivative of the direction are separate.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : E → ℝ} {x e : E} {l U : ℝ}

/-- The gauge of the Wulff shape for the integrand frozen at the origin.
The supremum is attained under the hypotheses of `wulffGauge_max`. -/
@[expose] noncomputable def wulffGauge (G : E → ℝ) (x : E) : ℝ :=
  ⨆ z : sphere (0 : E) 1, ⟪x, z.val⟫ / G z.val

omit [InnerProductSpace ℝ E] in
private theorem unit_ne_zero (he : ‖e‖ = 1) : e ≠ 0 :=
  norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)

private theorem norm_normalized (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Uniqueness at x forces all nearby maximizing vectors into any prescribed
neighborhood of the maximizing vector at x. -/
private theorem eventually_support_close
    {K : Set E} {u : E → E} (hK : IsCompact K) (hu : ∀ z ∈ K, ContinuousAt u z)
    (hstrict : ∀ z ∈ K, z ≠ e → ⟪u z, x⟫ < ⟪u e, x⟫)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, ⟪u z, y⟫ < ⟪u e, y⟫ ∨ ‖u z - u e‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually ?_
  intro z hz
  have hc : ContinuousAt (fun p : E × E => u p.2) (x, z) := (hu z hz).comp continuousAt_snd
  by_cases h : z = e
  · have hd : ContinuousAt (fun p : E × E => ‖u p.2 - u e‖) (x, z) :=
      (hc.sub continuousAt_const).norm
    have ht := hd.eventually_lt (continuousAt_const (y := ε))
      (by simpa only [h, sub_self, norm_zero] using hε)
    exact ht.mono fun _ hy => Or.inr hy
  · have hl : ContinuousAt (fun p : E × E => ⟪u p.2, p.1⟫) (x, z) :=
      hc.inner continuousAt_fst
    have hr : ContinuousAt (fun p : E × E => ⟪u e, p.1⟫) (x, z) :=
      continuousAt_const.inner continuousAt_fst
    exact (hl.eventually_lt hr (hstrict z hz h)).mono fun _ hy => Or.inl hy

/-- At a unique maximum the error in using the supporting linear form at x
is bounded by the change of maximizing vector times the displacement. -/
private theorem hasGradientAt_of_unique_support [CompleteSpace E]
    {K : Set E} {u : E → E} {f : E → ℝ}
    (hK : IsCompact K) (hu : ∀ z ∈ K, ContinuousAt u z)
    (hm : ∀ y, (∃ z ∈ K, f y = ⟪u z, y⟫) ∧ ∀ z ∈ K, ⟪u z, y⟫ ≤ f y)
    (he : e ∈ K) (hx : f x = ⟪u e, x⟫)
    (huniq : ∀ z ∈ K, f x = ⟪u z, x⟫ → z = e) :
    HasGradientAt f (u e) x := by
  have hstrict (z) (hz : z ∈ K) (hne : z ≠ e) : ⟪u z, x⟫ < ⟪u e, x⟫ := by
    rw [← hx]
    exact lt_of_le_of_ne ((hm x).2 z hz) fun h => hne (huniq z hz h.symm)
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_support_close hK hu hstrict hε] with y hy
  obtain ⟨z, hz, hzy⟩ := (hm y).1
  have hsmall := (hy z hz).resolve_left (by rw [← hzy]; exact not_lt.mpr ((hm y).2 e he))
  have hpos : 0 ≤ f y - f x - ⟪u e, y - x⟫ := by
    rw [inner_sub_right, hx]
    linarith only [(hm y).2 e he]
  rw [toDual_apply_apply, Real.norm_of_nonneg hpos]
  calc
    _ ≤ ⟪u z - u e, y - x⟫ := by
      rw [inner_sub_left, inner_sub_right (u z), hzy]
      linarith only [(hm x).2 z hz]
    _ ≤ ‖u z - u e‖ * ‖y - x‖ := real_inner_le_norm _ _
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

variable [FiniteDimensional ℝ E] [Nontrivial E]
  (hl : 0 < l) (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
  (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
  (hb : ∀ z, ‖z‖ = 1 → l ≤ G z ∧ G z ≤ U)

include hl hc hb

/-- The maximum in the definition of ρ is attained, including when x = 0. -/
theorem wulffGauge_max (x : E) :
    (∃ e, ‖e‖ = 1 ∧ wulffGauge G x = ⟪x, e⟫ / G e) ∧
      ∀ z, ‖z‖ = 1 → ⟪x, z⟫ / G z ≤ wulffGauge G x := by
  have hcont : ContinuousOn (fun z => ⟪x, z⟫ / G z) (sphere (0 : E) 1) := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz
    have hg := (hc z (unit_ne_zero hn)).continuousAt
    have hi : ContinuousAt (fun w => ⟪x, w⟫) z := continuousAt_const.inner continuousAt_id
    exact (hi.div hg (hl.trans_le (hb z hn).1).ne').continuousWithinAt
  obtain ⟨e, he, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont
  have hval : wulffGauge G x = ⟪x, e⟫ / G e := hm.iSup_eq he
  refine ⟨⟨e, mem_sphere_zero_iff_norm.mp he, hval⟩, fun z hz => ?_⟩
  rw [hval]
  exact hm (mem_sphere_zero_iff_norm.mpr hz)

/-- Comparison of the frozen gauge with the Euclidean norm (§3). -/
theorem wulffGauge_comparable (x : E) :
    ‖x‖ / U ≤ wulffGauge G x ∧ wulffGauge G x ≤ ‖x‖ / l := by
  obtain ⟨⟨e, he, hval⟩, hmax⟩ := wulffGauge_max hl hc hb x
  constructor
  · by_cases hx : x = 0
    · rw [hval, hx, norm_zero, inner_zero_left, zero_div, zero_div]
    have hn := norm_normalized hx
    have hi : ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
    apply le_trans _ (hmax _ hn)
    rw [hi]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (hl.trans_le (hb _ hn).1) (hb _ hn).2
  · rw [hval]
    have hi : ⟪x, e⟫ ≤ ‖x‖ := by simpa only [he, mul_one] using real_inner_le_norm x e
    exact (div_le_div_of_nonneg_right hi (hl.le.trans (hb _ he).1)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hl (hb _ he).1)

theorem wulffGauge_pos (hx : x ≠ 0) : 0 < wulffGauge G x := by
  have hbound := hb _ (norm_normalized hx)
  exact (div_pos (norm_pos_iff.mpr hx) (hl.trans_le (hbound.1.trans hbound.2))).trans_le
    (wulffGauge_comparable hl hc hb x).1

include hh

/-- Homogeneity extends the support inequality from the sphere to all vectors. -/
theorem inner_le_wulffGauge_mul (x z : E) : ⟪x, z⟫ ≤ wulffGauge G x * G z := by
  by_cases hz : z = 0
  · have h₀ : G 0 = 0 := by simpa only [zero_smul, abs_zero, zero_mul] using hh z 0
    rw [hz, h₀, mul_zero, inner_zero_right]
  have hn := norm_normalized hz
  have hr := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hs := (div_le_iff₀ (hl.trans_le (hb _ hn).1)).mp ((wulffGauge_max hl hc hb x).2 _ hn)
  rw [real_inner_smul_right, hh, abs_of_pos hr, mul_left_comm (wulffGauge G x)] at hs
  exact (mul_le_mul_iff_right₀ hr).mp hs

/-- The first identity in §3. At a maximizer the nonnegative function
ρ(x) G(z) − ⟪x,z⟫ has an unconstrained minimum, so its derivative vanishes. -/
theorem eq_wulffGauge_smul_gradient (he : ‖e‖ = 1)
    (hval : wulffGauge G x = ⟪x, e⟫ / G e) : x = wulffGauge G x • gradient G e := by
  have heq := (eq_div_iff (hl.trans_le (hb e he).1).ne').mp hval
  have hm : IsMinOn (fun z => wulffGauge G x * G z - ⟪x, z⟫) univ e := by
    refine isMinOn_univ_iff.mpr fun z => ?_
    rw [heq, sub_self]
    exact sub_nonneg.mpr (inner_le_wulffGauge_mul hl hh hc hb x z)
  have hd := ((hc _ (unit_ne_zero he)).differentiableAt (by norm_num)).hasFDerivAt
  have hzero := (hm.isLocalMin univ_mem).hasFDerivAt_eq_zero
    ((hd.const_mul (wulffGauge G x)).fun_sub (innerSL ℝ x).hasFDerivAt)
  apply ext_inner_right ℝ
  intro z
  rw [real_inner_smul_left, inner_gradient_left]
  exact (DFunLike.congr_fun (sub_eq_zero.mp hzero) z).symm

variable (ht : ∀ z, ‖z‖ = 1 → ∀ w : E, ⟪z, w⟫ = 0 →
  l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z w w)

include ht

/-- Strict support excludes a second maximizing direction at nonzero x. -/
theorem existsUnique_wulffGauge_max (hx : x ≠ 0) :
    ∃! e, ‖e‖ = 1 ∧ wulffGauge G x = ⟪x, e⟫ / G e := by
  obtain ⟨e, he, hval⟩ := (wulffGauge_max hl hc hb x).1
  refine ⟨e, ⟨he, hval⟩, ?_⟩
  rintro n ⟨hn, hnval⟩
  have hxg := eq_wulffGauge_smul_gradient hl hh hc hb he hval
  have hne : G n = fderiv ℝ G e n := by
    apply mul_left_cancel₀ (wulffGauge_pos hl hc hb hx).ne'
    rw [(eq_div_iff (hl.trans_le (hb n hn).1).ne').mp hnval]
    simpa only [real_inner_smul_left, inner_gradient_left] using
      congrArg (fun y => ⟪y, n⟫) hxg
  have hconv := (shifted_convex_of_elliptic hl hh hc (fun z hz => (hb z hz).1) ht).2
  have hd := ((hc _ (unit_ne_zero he)).differentiableAt (by norm_num)).hasFDerivAt
  have hdbl : G (e + e) = 2 * G e := by
    simpa only [two_smul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hh e 2
  have heven : G (-n) = G n := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hh n (-1)
  have hs := (signed_support_of_convex hconv hdbl heven he hn hd).1
  rw [hne, sub_self] at hs
  have hin : 1 - ⟪e, n⟫ ≤ 0 := nonpos_of_mul_nonpos_right hs (half_pos hl)
  apply Eq.symm
  apply eq_of_norm_sub_eq_zero
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real, he, hn]
  linarith only [hin]

/-- The second identity in §3, as a Fréchet derivative in gradient form.
This does not require differentiability of the maximizing direction. -/
theorem hasGradientAt_wulffGauge (hx : x ≠ 0) (he : ‖e‖ = 1)
    (hval : wulffGauge G x = ⟪x, e⟫ / G e) :
    HasGradientAt (wulffGauge G) ((G e)⁻¹ • e) x := by
  let u (z : E) := (G z)⁻¹ • z
  have hp (z y : E) : ⟪u z, y⟫ = ⟪y, z⟫ / G z := by
    rw [show u z = (G z)⁻¹ • z from rfl, real_inner_smul_left, real_inner_comm z y,
      div_eq_mul_inv, mul_comm]
  refine hasGradientAt_of_unique_support (u := u) (isCompact_sphere (0 : E) 1) ?_ ?_
    (mem_sphere_zero_iff_norm.mpr he) (hval.trans (hp e x).symm) ?_
  · intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz
    have hg := (hc z (unit_ne_zero hn)).continuousAt
    exact (hg.inv₀ (hl.trans_le (hb z hn).1).ne').smul continuousAt_id
  · intro y
    obtain ⟨⟨z, hz, hzy⟩, hmax⟩ := wulffGauge_max hl hc hb y
    refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz, hzy.trans (hp z y).symm⟩, ?_⟩
    exact fun w hw => (hp w y).le.trans (hmax _ (mem_sphere_zero_iff_norm.mp hw))
  · intro z hz hv
    exact (existsUnique_wulffGauge_max hl hh hc hb ht hx).unique
      ⟨mem_sphere_zero_iff_norm.mp hz, hv.trans (hp z x)⟩ ⟨he, hval⟩

end RemovableSingularityLean.RemovalCriteria
