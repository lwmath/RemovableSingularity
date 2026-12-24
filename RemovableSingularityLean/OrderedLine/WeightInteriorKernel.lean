/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightComparison
public import RemovableSingularityLean.OrderedLine.OperatorBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix entries of the interior average

Appendix. For fixed bias the contributing lengths
for a given atom lie in an interval starting at its entry time and
of length at most a constant times its own radius. We integrate this
indicator directly. This gives a column estimate after squaring the
weight ratio, without a maximal inequality at an intermediate exponent.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {θmin C₀ : ℝ}

/-- The scalar matrix entry, including the mass of the input atom. -/
@[expose] noncomputable def interiorMatrix (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ : ℝ) (T : WithTop ℝ) (x y : ℝ) : ℝ :=
  interiorAverage s m k θ T (fun z => if y = z then (1 : ℝ) else 0) x

theorem interiorIntegrand_single (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (x : ℝ) (hy : y ∈ s) (u : Bias) (ht : 0 ≤ t) :
    interiorIntegrand s m k θ (fun z => if y = z then (1 : ℝ) else 0) x u t =
      if entryTime x y u ≤ t then
        k (-log (intervalMass s m x u t * t ^ θ)) / (intervalMass s m x u t * t) * m y
      else 0 := by
  simp only [interiorIntegrand, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_filter,
    hy, true_and, entryTime_le_iff _ _ _ ht]

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hy : y ∈ s)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hmin : 0 < θmin) (hlo : θmin ≤ θ)
    (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hJ : 0 ≤ J) (hK : ∀ v, k v ≤ C₀ / J)

include hm hx hy hθ hp in
theorem interiorMatrix_nonneg (T : WithTop ℝ) : 0 ≤ interiorMatrix s m k θ T x y := by
  unfold interiorMatrix interiorAverage
  rw [smul_eq_mul]
  refine mul_nonneg hθ.le (integral_nonneg fun u =>
    setIntegral_nonneg (measurableSet_lengthRange T) fun t ht => ?_)
  change 0 ≤ interiorIntegrand s m k θ (fun z => if y = z then (1 : ℝ) else 0) x u t
  rw [interiorIntegrand_single s m k θ x hy u ht.1.le]
  split
  · have hh := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.1.le)
    exact mul_nonneg (div_nonneg (hp _) (mul_pos hh ht.1).le) (hm y hy).le
  · exact le_rfl

include hJ hmin in
theorem four_le_radiusFactor : 4 ≤ radiusFactor J θmin := by
  rw [radiusFactor, ← log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4)]
  exact le_add_of_nonneg_left (div_nonneg hJ hmin.le)

include hm hx hθ hmin hlo hJ in
theorem interior_entry_gap (u : Bias) (ht : 0 < t)
    (hv : |-log (intervalMass s m x u t * t ^ θ) - L| ≤ J) :
    t ≤ entryTime x y u + radiusFactor J θmin * symmetricRadius s m θ L y := by
  let R := symmetricRadius s m θ L y
  have hr : 0 < R := symmetricRadius_pos hm ⟨_, hx⟩ hθ L y
  by_cases h : t ≤ entryTime x y u + 4 * R
  · exact h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (four_le_radiusFactor hmin hJ) hr.le) _)
  have he := (symmetricRadius_isLeast hm ⟨_, hx⟩ hθ L y).1.2
  have hs' := symmetricMass_le_intervalMass hm x y u hr.le (le_of_not_ge h)
  have hh : exp (-L) ≤ intervalMass s m x u t * R ^ θ :=
    he.trans (mul_le_mul_of_nonneg_right hs' (rpow_nonneg hr.le _))
  have hi := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  have ha := log_le_log (exp_pos _) hh
  have hb := (abs_le.mp hv).1
  rw [log_exp, log_mul hi.ne' (rpow_pos_of_pos hr _).ne', log_rpow hr] at ha
  rw [log_mul hi.ne' (rpow_pos_of_pos ht _).ne', log_rpow ht] at hb
  have hl : log t - log R ≤ J / θmin :=
    (show log t - log R ≤ J / θ by
      rw [le_div_iff₀ hθ]
      linarith only [ha, hb]).trans (div_le_div_of_nonneg_left hJ hmin hlo)
  refine le_trans ?_ (le_add_of_nonneg_left (entryTime_nonneg x y u))
  change t ≤ exp (J / θmin + log 4) * R
  rw [← log_le_log_iff ht (mul_pos (exp_pos _) hr), log_mul (exp_pos _).ne' hr.ne', log_exp]
  linarith only [hl, log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

/-- Bound for the continuous density on a contributing interval. -/
@[expose] noncomputable def interiorDensityBound (C₀ J D θ L R : ℝ) : ℝ :=
  C₀ / J * (exp (L + J + θ * log R) * D / R)

include hm hx hθ hθ' hmin hlo hJ hp hK in
theorem interior_density_le (u : Bias) (ht : 0 < t)
    (hv : |-log (intervalMass s m x u t * t ^ θ) - L| ≤ J) :
    k (-log (intervalMass s m x u t * t ^ θ)) / (intervalMass s m x u t * t) ≤
      interiorDensityBound C₀ J (radiusFactor J θmin) θ L (symmetricRadius s m θ L x) := by
  let R := symmetricRadius s m θ L x
  let D := radiusFactor J θmin
  let σ := intervalMass s m x u t
  have hr : 0 < R := symmetricRadius_pos hm ⟨_, hx⟩ hθ L x
  have hd : 0 < D := exp_pos _
  have hs' : 0 < σ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  have hc : 0 ≤ C₀ / J := (hp 0).trans (hK 0)
  have he : R ≤ D * t := (interior_scale hm hx hθ hmin hlo u ht hv).1
  have h := log_le_log hr he
  rw [log_mul hd.ne' ht.ne'] at h
  have hb : -log (σ * t ^ θ) - L ≤ J := (abs_le.mp hv).2
  rw [log_mul hs'.ne' (rpow_pos_of_pos ht _).ne', log_rpow ht] at hb
  rw [div_eq_mul_inv, interiorDensityBound]
  refine mul_le_mul (hK _) ?_ (inv_nonneg.mpr (mul_pos hs' ht).le) hc
  change (σ * t)⁻¹ ≤ exp (L + J + θ * log R) * D / R
  rw [← log_le_log_iff (inv_pos.mpr (mul_pos hs' ht)) (div_pos (mul_pos (exp_pos _) hd) hr),
    log_inv, log_mul hs'.ne' ht.ne', log_div (mul_pos (exp_pos _) hd).ne' hr.ne',
    log_mul (exp_pos _).ne' hd.ne', log_exp]
  have hD : 0 ≤ log D := log_nonneg (one_le_radiusFactor hJ hmin)
  linarith only [hb, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθ'), mul_nonneg hθ.le hD]

include hm hx hy hθ hθ' hmin hlo hk hs hp hJ hK in
theorem interiorMatrix_le (T : WithTop ℝ) :
    let R := symmetricRadius s m θ L
    let D := radiusFactor J θmin
    let B := interiorDensityBound C₀ J D θ L (R x)
    interiorMatrix s m k θ T x y ≤
      if |x - y| ≤ D * R x then D * R y * (B * m y) else 0 := by
  intro R D B
  let Z := fun z => if y = z then (1 : ℝ) else 0
  let F := interiorIntegrand s m k θ Z x
  let A := if |x - y| ≤ D * R x then D * R y * (B * m y) else 0
  have hd : 0 < D := exp_pos _
  have hr (z : ℝ) : 0 < R z := symmetricRadius_pos hm ⟨_, hx⟩ hθ L z
  have hB : 0 ≤ B := mul_nonneg ((hp 0).trans (hK 0))
    (div_nonneg (mul_pos (exp_pos _) hd).le (hr x).le)
  have hc : 0 ≤ B * m y := mul_nonneg hB (hm y hy).le
  have ha : 0 ≤ A := by
    unfold A
    split
    · exact mul_nonneg (mul_pos hd (hr y)).le hc
    · exact le_rfl
  have hi := integrable_interiorIntegrand hm hx hθ hk hs Z T
  have hu : Integrable (fun u => ∫ t in lengthRange T, F u t) biasMeasure :=
    hi.1.integral_prod_left
  change θ * (∫ u, ∫ t in lengthRange T, F u t ∂volume ∂biasMeasure) ≤ A
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hθ.le) (mul_le_of_le_one_left ha hθ')
  suffices hh : ∀ u, (∫ t in lengthRange T, F u t) ≤ A by
    exact (integral_mono hu (integrable_const A) hh).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  intro u
  let I := Set.Icc (entryTime x y u) (entryTime x y u + D * R y)
  let C := if |x - y| ≤ D * R x then B * m y else 0
  let g := I.indicator (fun _ => C)
  have hn : 0 ≤ C := by unfold C; split <;> first | exact hc | exact le_rfl
  have hg : Integrable g := IntegrableOn.integrable_indicator
    (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
  have hgn : ∀ t, 0 ≤ g t := Set.indicator_nonneg (fun _ _ => hn)
  have hle : ∀ t ∈ lengthRange T, F u t ≤ g t := by
    intro t ht
    let v := -log (intervalMass s m x u t * t ^ θ)
    unfold F Z
    rw [interiorIntegrand_single _ _ _ _ _ hy _ ht.1.le]
    split
    next ht' =>
      by_cases hv : k v = 0
      · change k v / _ * m y ≤ _
        rw [hv, zero_div, zero_mul]
        exact hgn t
      have hv' : |v - L| ≤ J := abs_sub_le_iff.mpr
        ⟨by linarith only [(hs hv).2], by linarith only [(hs hv).1]⟩
      have ht'' : t ≤ D * R x := (interior_scale hm hx hθ hmin hlo u ht.1 hv').2
      have hxy := (abs_sub_le_entryTime x y u).trans (ht'.trans ht'')
      have htI : t ∈ I := ⟨ht', interior_entry_gap hm hx hθ hmin hlo hJ u ht.1 hv'⟩
      unfold g C
      rw [Set.indicator_of_mem htI, ite_eq_left hxy]
      exact mul_le_mul_of_nonneg_right
        (interior_density_le hm hx hθ hθ' hmin hlo hp hJ hK u ht.1 hv') (hm y hy).le
    next => exact hgn t
  refine (integral_mono_ae (hi.2 u) hg.integrableOn
    ((ae_restrict_mem (measurableSet_lengthRange T)).mono hle)).trans ?_
  refine (setIntegral_le_integral hg (Filter.Eventually.of_forall hgn)).trans_eq ?_
  unfold g I
  rw [integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc, add_sub_cancel_left,
    max_eq_left (mul_pos hd (hr y)).le, smul_eq_mul]
  unfold C A
  rw [mul_ite, mul_zero]

end RemovableSingularityLean.OrderedLine
