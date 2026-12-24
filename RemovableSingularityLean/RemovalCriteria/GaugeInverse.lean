/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.Gauge
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth polar coordinates for the frozen Wulff shape

§3. Identify the coordinates (s,e), with s positive and e a unit vector,
with the vector s • e. In these coordinates the forward map is z ↦ ‖z‖ • ∇G(z).
Its inverse away from zero is x ↦ ρ(x) • e(x). Differentiating the inverse
identity gives a direction derivative bound depending only on H1 and H3.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology InnerProductSpace NormedSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : E → ℝ} {e x : E} {l U : ℝ}

omit [InnerProductSpace ℝ E] in
private theorem nonzero_of_unit_norm (he : ‖e‖ = 1) : e ≠ 0 :=
  norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)

private theorem twice_smooth_off_zero (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 3 G z) :
    ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z :=
  fun z hz => (hc z hz).of_le (by norm_num)

private theorem fderiv_on_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hh : ∀ (z : E) (r : ℝ), 0 < r → f (r • z) = r • f z)
    {r : ℝ} (hr : 0 < r) (z : E) : fderiv ℝ f (r • z) = fderiv ℝ f z := by
  have h : (fun y => f (r • y)) = r • f := funext fun y => hh y r hr
  apply (smul_right_inj hr.ne').mp
  rw [← fderiv_comp_smul, h, fderiv_const_smul_field, Pi.smul_apply]

private theorem fderiv_norm_unit (he : ‖e‖ = 1) (v : E) :
    fderiv ℝ norm e v = ⟪e, v⟫ := by
  have h := contDiffAt_norm ℝ (n := 1) (nonzero_of_unit_norm he)
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt
  have hs := (hasStrictFDerivAt_norm_sq e).hasFDerivAt
  simp only [sq] at hs
  have hsq := DFunLike.congr_fun ((hd.fun_mul hd).unique hs) v
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  simpa only [add_apply, smul_apply, he, one_smul, two_smul, innerSL_apply_apply,
    two_mul] using hsq

/-- Pair the tangential equation with its unknown w, then cancel its norm. -/
private theorem tangent_derivative_estimate
    {s t : ℝ} {a b v w : E} (hs : 0 < s) (hl : 0 < l) (hu : 0 < U)
    (ha : ‖a‖ ≤ U) (ht : ‖t‖ ≤ ‖v‖ / l)
    (hm : l * ‖w‖ ^ 2 ≤ ⟪b, w⟫) (heq : s • b = v - t • a) :
    ‖w‖ ≤ (1 + U / l) / l / s * ‖v‖ := by
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  have hsub : ‖v - t • a‖ ≤ (1 + U / l) * ‖v‖ := by
    calc
      _ ≤ ‖v‖ + ‖t • a‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖v‖ / l * U := by
        rw [norm_smul]
        exact add_le_add_right (mul_le_mul ht ha (norm_nonneg _) (by positivity)) _
      _ = _ := by ring
  have hprod : s * l * ‖w‖ * ‖w‖ ≤ (1 + U / l) * ‖v‖ * ‖w‖ := by
    calc
      _ = s * (l * ‖w‖ ^ 2) := by ring
      _ ≤ s * ⟪b, w⟫ := mul_le_mul_of_nonneg_left hm hs.le
      _ = ⟪v - t • a, w⟫ := by rw [← real_inner_smul_left, heq]
      _ ≤ ‖v - t • a‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, div_mul_eq_mul_div, le_div_iff₀ hl]
  calc
    ‖w‖ * s * l = s * l * ‖w‖ := by ring
    _ ≤ _ := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw)).mp hprod

variable [FiniteDimensional ℝ E]

/-- The polar direction off zero is the unit vector in the direction of Dρ.
The theorem `wulffDirection_spec` identifies it with the unique maximizer
at every nonzero point. -/
@[expose] noncomputable def wulffDirection (G : E → ℝ) (x : E) : E :=
  NormedSpace.normalize (gradient (wulffGauge G) x)

private theorem gradient_contDiffAt_two (hc : ContDiffAt ℝ 3 G e) :
    ContDiffAt ℝ 2 (gradient G) e :=
  (toDual ℝ E).symm.contDiff.contDiffAt.comp e (hc.fderiv_right (by norm_num))

/-- The derivative of the gradient represents the vertical Hessian. -/
private theorem inner_fderiv_gradient (hc : ContDiffAt ℝ 3 G e) (v w : E) :
    ⟪fderiv ℝ (gradient G) e v, w⟫ = fderiv ℝ (fderiv ℝ G) e v w := by
  have hd := ((gradient_contDiffAt_two hc).differentiableAt (by norm_num)).hasFDerivAt
  have ht := (toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt.comp e hd
  have h : (toDual ℝ E).toContinuousLinearEquiv ∘ gradient G = fderiv ℝ G :=
    toDual_comp_gradient
  rw [h] at ht
  rw [ht.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private theorem gradient_on_ray (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
    {r : ℝ} (hr : 0 < r) (z : E) : gradient G (r • z) = gradient G z := by
  have h : ∀ (y : E) (t : ℝ), 0 < t → G (t • y) = t • G y := by
    intro y t ht
    rw [hh, abs_of_pos ht, smul_eq_mul]
  exact (toDual ℝ E).injective (by rw [toDual_gradient, toDual_gradient, fderiv_on_ray h hr])

private theorem gradient_euler (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
    (hc : ContDiffAt ℝ 3 G e) : ⟪gradient G e, e⟫ = G e := by
  rw [inner_gradient_left]
  have hd := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
  rw [hh, abs_of_pos hr, smul_eq_mul]

private theorem inner_fderiv_gradient_radial
    (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
    (hc : ContDiffAt ℝ 3 G e) (v : E) : ⟪fderiv ℝ (gradient G) e v, e⟫ = 0 := by
  have hd := ((gradient_contDiffAt_two hc).differentiableAt (by norm_num)).hasFDerivAt
  have hrad : fderiv ℝ (gradient G) e e = 0 := by
    have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ))
    rw [zero_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (gradient_on_ray hh hr e).trans (one_smul ℝ _).symm
  have hsymm := hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  rw [inner_fderiv_gradient hc, hsymm v e, ← inner_fderiv_gradient hc, hrad, inner_zero_left]

private theorem contDiffAt_inverse_of_injective_fderiv
    {F H : E → E} {z : E} (hc : ContDiffAt ℝ 2 F z)
    (hi : Function.Injective (fderiv ℝ F z)) (hinv : ∀ᶠ w in 𝓝 z, H (F w) = w) :
    ContDiffAt ℝ 2 H (F z) := by
  let L : E →ₗ[ℝ] E := (fderiv ℝ F z).toLinearMap
  have hb : Function.Bijective L := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let A := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
  have hd : HasFDerivAt F (A : E →L[ℝ] E) z :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasStrictFDerivAt F (A : E →L[ℝ] E) z := hc.hasStrictFDerivAt hd (by norm_num)
  exact (hc.to_localInverse hd (by norm_num)).congr_of_eventuallyEq
    (hs.localInverse_unique hinv)

private noncomputable def polarMap (G : E → ℝ) (z : E) := ‖z‖ • gradient G z

private theorem polarMap_smul (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
    (z : E) (t : ℝ) (ht : 0 < t) : polarMap G (t • z) = t • polarMap G z := by
  rw [polarMap, polarMap, norm_smul, Real.norm_of_nonneg ht.le, gradient_on_ray hh ht,
    mul_smul]

private theorem fderiv_polarMap_unit (hc : ContDiffAt ℝ 3 G e)
    (he : ‖e‖ = 1) (v : E) :
    fderiv ℝ (polarMap G) e v =
      fderiv ℝ (gradient G) e v + ⟪e, v⟫ • gradient G e := by
  have hn := contDiffAt_norm ℝ (n := 1) (nonzero_of_unit_norm he)
  have hd := (hn.differentiableAt one_ne_zero).hasFDerivAt
  have hg := ((gradient_contDiffAt_two hc).differentiableAt (by norm_num)).hasFDerivAt
  unfold polarMap
  rw [(hd.fun_smul hg).fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_norm_unit he, he, one_smul]

/-- Pair the differential with the unit normal to detect the radial component.
H3 detects the remaining tangent component. -/
private theorem injective_fderiv_polarMap_unit (hl : 0 < l)
    (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
    (hc : ContDiffAt ℝ 3 G e) (he : ‖e‖ = 1) (hb : l ≤ G e)
    (ht : ∀ v : E, ⟪e, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) e v v) :
    Function.Injective (fderiv ℝ (polarMap G) e) := by
  suffices hk : ∀ v, fderiv ℝ (polarMap G) e v = 0 → v = 0 by
    intro v w h
    exact sub_eq_zero.mp (hk (v - w) (by rw [map_sub, h, sub_self]))
  intro v hv
  rw [fderiv_polarMap_unit hc he] at hv
  have hrad := congrArg (fun q => ⟪q, e⟫) hv
  rw [inner_add_left, inner_fderiv_gradient_radial hh hc, zero_add, real_inner_smul_left,
    gradient_euler hh hc, inner_zero_left] at hrad
  have horth := (mul_eq_zero.mp hrad).resolve_right (hl.trans_le hb).ne'
  rw [horth, zero_smul, add_zero] at hv
  have hlow := ht v horth
  rw [← inner_fderiv_gradient hc, hv, inner_zero_left] at hlow
  by_contra hne
  exact (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge hlow

variable [Nontrivial E]
  (hl : 0 < l) (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
  (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 3 G z)
  (hb : ∀ z, ‖z‖ = 1 → l ≤ G z ∧ G z ≤ U)
  (ht : ∀ z, ‖z‖ = 1 → ∀ w : E, ⟪z, w⟫ = 0 →
    l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z w w)

include hl hh hc hb ht

/-- The polar direction agrees with every maximizing unit vector off zero. -/
theorem wulffDirection_eq (hx : x ≠ 0) (he : ‖e‖ = 1)
    (hval : wulffGauge G x = ⟪x, e⟫ / G e) : wulffDirection G x = e := by
  have hc₂ := twice_smooth_off_zero hc
  have hg := hasGradientAt_wulffGauge hl hh hc₂ hb ht hx he hval
  rw [wulffDirection, hg.gradient, normalize_smul_of_pos (inv_pos.mpr (hl.trans_le (hb e he).1)),
    normalize_eq_self_of_norm_eq_one he]

/-- At every nonzero point the direction is unit, attains the defining
maximum, and recovers x from the two polar coordinates. -/
theorem wulffDirection_spec (hx : x ≠ 0) :
    ‖wulffDirection G x‖ = 1 ∧
    wulffGauge G x = ⟪x, wulffDirection G x⟫ / G (wulffDirection G x) ∧
    wulffGauge G x • gradient G (wulffDirection G x) = x := by
  have hc₂ := twice_smooth_off_zero hc
  obtain ⟨e, he, hv⟩ := (wulffGauge_max hl hc₂ hb x).1
  rw [wulffDirection_eq hl hh hc hb ht hx he hv]
  exact ⟨he, hv, (eq_wulffGauge_smul_gradient hl hh hc₂ hb he hv).symm⟩

/-- Conversely every positive multiple of a support point has the stated
radius and direction. Together with `wulffDirection_spec` this identifies the
inverse in §3 on its full domain. -/
theorem wulffGauge_direction_smul_gradient {s : ℝ} (hs : 0 < s) (he : ‖e‖ = 1) :
    wulffGauge G (s • gradient G e) = s ∧ wulffDirection G (s • gradient G e) = e := by
  have hc₂ := twice_smooth_off_zero hc
  have hce := hc e (nonzero_of_unit_norm he)
  have hge := hl.trans_le (hb e he).1
  have heuler := gradient_euler hh hce
  have hne : s • gradient G e ≠ 0 := by
    apply smul_ne_zero hs.ne'
    intro h
    rw [h, inner_zero_left] at heuler
    exact hge.ne heuler
  have hv : ⟪s • gradient G e, e⟫ / G e = s := by
    rw [real_inner_smul_left, heuler, mul_div_cancel_right₀ _ hge.ne']
  obtain ⟨⟨n, hn, hnval⟩, hmax⟩ := wulffGauge_max hl hc₂ hb (s • gradient G e)
  have hconv := (shifted_convex_of_elliptic hl hh hc₂ (fun z hz => (hb z hz).1) ht).2
  have hd := (hce.differentiableAt (by norm_num)).hasFDerivAt
  have hdbl : G (e + e) = 2 * G e := by
    simpa only [two_smul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hh e 2
  have heven : G (-n) = G n := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hh n (-1)
  have hsup := (signed_support_of_convex hconv hdbl heven he hn hd).1
  have hin : ⟪e, n⟫ ≤ 1 := by
    simpa only [he, hn, mul_one] using real_inner_le_norm e n
  have hle : fderiv ℝ G e n ≤ G n :=
    sub_nonneg.mp ((mul_nonneg (half_pos hl).le (sub_nonneg.mpr hin)).trans hsup)
  have hρ : wulffGauge G (s • gradient G e) = s := by
    refine le_antisymm ?_ (hv.ge.trans (hmax _ he))
    rw [hnval, div_le_iff₀ (hl.trans_le (hb _ hn).1), real_inner_smul_left,
      inner_gradient_left]
    exact mul_le_mul_of_nonneg_left hle hs.le
  exact ⟨hρ, wulffDirection_eq hl hh hc hb ht hne he (hρ.trans hv.symm)⟩

/-- In Cartesian coordinates the inverse is the product of the radius and
the direction. The inverse function theorem applies at each nonzero preimage. -/
private theorem contDiffAt_scaled_direction (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y => wulffGauge G y • wulffDirection G y) x := by
  let e := wulffDirection G x
  let s := wulffGauge G x
  have hc₂ := twice_smooth_off_zero hc
  have he : ‖e‖ = 1 := (wulffDirection_spec hl hh hc hb ht hx).1
  have hs : 0 < s := wulffGauge_pos hl hc₂ hb hx
  have hz : s • e ≠ 0 := smul_ne_zero hs.ne' (nonzero_of_unit_norm he)
  have hval : polarMap G (s • e) = x := by
    rw [polarMap_smul hh _ _ hs, polarMap, he, one_smul]
    exact (wulffDirection_spec hl hh hc hb ht hx).2.2
  have hdiff : ContDiffAt ℝ 2 (polarMap G) (s • e) :=
    (contDiffAt_norm ℝ hz).smul (gradient_contDiffAt_two (hc _ hz))
  have hi : Function.Injective (fderiv ℝ (polarMap G) (s • e)) := by
    rw [fderiv_on_ray (polarMap_smul hh) hs]
    exact injective_fderiv_polarMap_unit hl hh (hc _ (nonzero_of_unit_norm he)) he
      (hb _ he).1 (ht _ he)
  have hinv : ∀ᶠ z in 𝓝 (s • e),
      wulffGauge G (polarMap G z) • wulffDirection G (polarMap G z) = z := by
    filter_upwards [eventually_ne_nhds hz] with z hne
    have hr := norm_pos_iff.mpr hne
    have hu := wulffGauge_direction_smul_gradient hl hh hc hb ht hr (norm_normalize hne)
    have hp : polarMap G z = ‖z‖ • gradient G (NormedSpace.normalize z) := by
      rw [polarMap, NormedSpace.normalize, gradient_on_ray hh (inv_pos.mpr hr)]
    rw [hp, hu.1, hu.2, norm_smul_normalize]
  have h := contDiffAt_inverse_of_injective_fderiv
    (H := fun y => wulffGauge G y • wulffDirection G y) hdiff hi hinv
  rw [hval] at h
  exact h

/-- Both components of the inverse in §3 are C² off the origin. -/
theorem contDiffAt_wulffGauge_direction (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (wulffGauge G) x ∧ ContDiffAt ℝ 2 (wulffDirection G) x := by
  let H (y) := wulffGauge G y • wulffDirection G y
  have hc₂ := twice_smooth_off_zero hc
  have hs (y) (hy : y ≠ 0) := wulffGauge_pos hl hc₂ hb hy
  have hn (y) (hy : y ≠ 0) : ‖H y‖ = wulffGauge G y := by
    dsimp only [H]
    rw [norm_smul, (wulffDirection_spec hl hh hc hb ht hy).1,
      Real.norm_of_nonneg (hs y hy).le, mul_one]
  have hH : ContDiffAt ℝ 2 H x := contDiffAt_scaled_direction hl hh hc hb ht hx
  have hne : H x ≠ 0 := norm_ne_zero_iff.mp ((hn x hx).trans_ne (hs x hx).ne')
  have hρ : ContDiffAt ℝ 2 (wulffGauge G) x := by
    apply (hH.norm ℝ hne).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (hn y hy).symm
  refine ⟨hρ, ((hρ.inv (hs x hx).ne').smul hH).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (inv_smul_smul₀ (hs y hy).ne' (wulffDirection G y)).symm

/-- Tangency of the derivative of the unit direction. -/
theorem inner_wulffDirection_fderiv (hx : x ≠ 0) (v : E) :
    ⟪wulffDirection G x, fderiv ℝ (wulffDirection G) x v⟫ = 0 := by
  have he := (contDiffAt_wulffGauge_direction hl hh hc hb ht hx).2
  have hd := (he.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 x] fun y => ‖wulffDirection G y‖ ^ 2 := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [(wulffDirection_spec hl hh hc hb ht hy).1, one_pow]
  have hzero := (hd.norm_sq.congr_of_eventuallyEq hn).unique
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x)
  have heq := DFunLike.congr_fun hzero v
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  simpa only [two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, two_mul, add_zero] using heq

/-- Differentiate x = ρ(x) ∇G(e(x)) and isolate the term with De. -/
theorem wulffGauge_smul_fderiv_gradient (hx : x ≠ 0) (v : E) :
    wulffGauge G x • fderiv ℝ (gradient G) (wulffDirection G x)
        (fderiv ℝ (wulffDirection G) x v) =
      v - fderiv ℝ (wulffGauge G) x v • gradient G (wulffDirection G x) := by
  obtain ⟨hρ, he⟩ := contDiffAt_wulffGauge_direction hl hh hc hb ht hx
  have hd := (he.differentiableAt (by norm_num)).hasFDerivAt
  have hs := (hρ.differentiableAt (by norm_num)).hasFDerivAt
  have hunit := (wulffDirection_spec hl hh hc hb ht hx).1
  have hg := gradient_contDiffAt_two (hc _ (nonzero_of_unit_norm hunit))
  have hdg := (hg.differentiableAt (by norm_num)).hasFDerivAt.comp x hd
  have h : id =ᶠ[𝓝 x] (fun y => wulffGauge G y • (gradient G ∘ wulffDirection G) y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (wulffDirection_spec hl hh hc hb ht hy).2.2.symm
  have heq := ((hs.fun_smul hdg).congr_of_eventuallyEq h).unique (hasFDerivAt_id x)
  apply eq_sub_iff_add_eq.mpr
  exact DFunLike.congr_fun heq v

/-- The support point has norm bounded by the upper bound in H1. -/
theorem norm_gradient_wulffDirection_le (hx : x ≠ 0) :
    ‖gradient G (wulffDirection G x)‖ ≤ U := by
  have hc₂ := twice_smooth_off_zero hc
  have hρ := wulffGauge_pos hl hc₂ hb hx
  obtain ⟨he, _, hval⟩ := wulffDirection_spec hl hh hc hb ht hx
  have hu := hl.trans_le ((hb _ he).1.trans (hb _ he).2)
  apply (mul_le_mul_iff_right₀ hρ).mp
  have hs := congrArg norm hval
  rw [norm_smul, Real.norm_of_nonneg hρ.le] at hs
  rw [hs]
  exact (div_le_iff₀ hu).mp (wulffGauge_comparable hl hc₂ hb x).1

/-- The derivative of the gauge has a uniform operator norm bound off zero. -/
theorem norm_fderiv_wulffGauge_le (hx : x ≠ 0) :
    ‖fderiv ℝ (wulffGauge G) x‖ ≤ l⁻¹ := by
  obtain ⟨he, hv, _⟩ := wulffDirection_spec hl hh hc hb ht hx
  have hd := hasGradientAt_wulffGauge hl hh (twice_smooth_off_zero hc) hb ht hx he hv
  have hge := hl.trans_le (hb _ he).1
  rw [hd.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map, norm_smul, he,
    mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hge.le)]
  exact inv_anti₀ hl (hb _ he).1

/-- §3 with the explicit constant (1 + U/l) / l, uniform in x. -/
theorem norm_fderiv_wulffDirection_le (hx : x ≠ 0) :
    ‖fderiv ℝ (wulffDirection G) x‖ ≤ (1 + U / l) / l / wulffGauge G x := by
  have hc₂ := twice_smooth_off_zero hc
  have hρ := wulffGauge_pos hl hc₂ hb hx
  have he := (wulffDirection_spec hl hh hc hb ht hx).1
  have hu := hl.trans_le ((hb _ he).1.trans (hb _ he).2)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have htang := inner_wulffDirection_fderiv hl hh hc hb ht hx v
  have hlow := ht _ he _ htang
  rw [← inner_fderiv_gradient (hc _ (nonzero_of_unit_norm he))] at hlow
  have hδ : ‖fderiv ℝ (wulffGauge G) x v‖ ≤ ‖v‖ / l := by
    rw [div_eq_inv_mul]
    exact (fderiv ℝ (wulffGauge G) x).le_of_opNorm_le
      (norm_fderiv_wulffGauge_le hl hh hc hb ht hx) v
  exact tangent_derivative_estimate hρ hl hu
    (norm_gradient_wulffDirection_le hl hh hc hb ht hx) hδ hlow
    (wulffGauge_smul_fderiv_gradient hl hh hc hb ht hx v)

end RemovableSingularityLean.RemovalCriteria
