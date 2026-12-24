/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbEdgeDrift
public import RemovableSingularityLean.OrderedLine.PerturbDropSum
public import RemovableSingularityLean.OrderedLine.PerturbAdmitted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# A single vector or scalar entry integral

The variable `r` is the fraction of the incoming atom which has
been admitted. Applying a constant map to the mean gives the
vector drop. Applying an affine functional gives the edge operator.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {s : Finset ℝ} {m k g R : ℝ → ℝ} {V : ℝ → E} {F : E → G}
  {θ T x y C : ℝ}

/-- Fractional form of the density at an entry before the cutoff. -/
@[expose] noncomputable def fractionalDrop (s : Finset ℝ) (m g : ℝ → ℝ)
    (θ T x y : ℝ) (u : Bias) (r : ℝ) : ℝ :=
  if entryTime x y u < T then
    fractionalDensity g θ (m y) (entryMass s m x y u (m y * r)) (entryTime x y u)
  else 0

/-- One entry with a test function of the interpolated mean. -/
@[expose] noncomputable def testedEntry (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ T x y : ℝ) (V : ℝ → E) (F : E → G) (u : Bias) : G :=
  if entryTime x y u < T then
    ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q • F (entryMean s m V x y u q)
  else 0

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hy : y ∈ s) (hne : y ≠ x)

omit [CompleteSpace G] in
private theorem fractional_change {a : ℝ} (ha : 0 < a) (f : ℝ → G) :
    (∫ q in Set.Ioc 0 a, f q) = ∫ r in Set.Ioc (0 : ℝ) 1, a • f (a * r) := by
  rw [integral_smul, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one,
    intervalIntegral.integral_of_le ha.le]

include hm hy in
theorem integral_fractionalDrop (g : ℝ → ℝ) (θ T x : ℝ) (u : Bias) :
    (∫ r in Set.Ioc (0 : ℝ) 1, fractionalDrop s m g θ T x y u r) =
      entryDrop s m g θ T x y u := by
  unfold fractionalDrop entryDrop
  by_cases h : entryTime x y u < T
  · simp only [ite_eq_left h]
    rw [fractional_change (hm y hy)]
    rfl
  · simp only [ite_eq_right h, integral_zero]

include hm hy in
omit [CompleteSpace G] in
theorem testedEntry_eq_fractional (k : ℝ → ℝ) (θ T x : ℝ)
    (V : ℝ → E) (F : E → G) (u : Bias) :
    testedEntry s m k θ T x y V F u = ∫ r in Set.Ioc (0 : ℝ) 1,
      fractionalDrop s m k θ T x y u r • F (entryMean s m V x y u (m y * r)) := by
  unfold fractionalDrop testedEntry
  by_cases h : entryTime x y u < T
  · simp only [ite_eq_left h]
    rw [fractional_change (hm y hy)]
    simp only [smul_smul, fractionalDensity, entryDensity]
  · simp only [ite_eq_right h, zero_smul, integral_zero]

include hm hx hy hne in
private theorem continuousOn_fractionalDrop (hg : Continuous g) (θ T : ℝ) (u : Bias) :
    ContinuousOn (fractionalDrop s m g θ T x y u) (Set.Icc 0 1) := by
  let a := fun r => entryMass s m x y u (m y * r)
  have hc : Continuous a :=
    continuous_const.add (continuous_const.mul continuous_id')
  have hp (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 < a r :=
    entryMass_pos hm hx hne u (mul_nonneg (hm y hy).le hr.1)
  unfold fractionalDrop
  by_cases h : entryTime x y u < T
  · simp only [ite_eq_left h, fractionalDensity]
    exact continuous_const.continuousOn.mul ((hg.comp_continuousOn
      (((hc.mul continuous_const).continuousOn.log (fun r hr =>
        (mul_pos (hp r hr) (rpow_pos_of_pos (entryTime_pos hne u) θ)).ne')).neg)).div
      hc.continuousOn (fun r hr => (hp r hr).ne'))
  · simp only [ite_eq_right h]
    exact continuous_const.continuousOn

include hm hx hy hne in
theorem integrableOn_fractionalDrop (hg : Continuous g) (θ T : ℝ) (u : Bias) :
    IntegrableOn (fractionalDrop s m g θ T x y u) (Set.Ioc 0 1) :=
  (continuousOn_fractionalDrop hm hx hy hne hg θ T u).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

include hm hx hy hne in
omit [CompleteSpace G] in
theorem integrableOn_tested_fraction (hk : Continuous k) (θ T : ℝ)
    (V : ℝ → E) (hF : Continuous F) (u : Bias) :
    IntegrableOn (fun r => fractionalDrop s m k θ T x y u r •
      F (entryMean s m V x y u (m y * r))) (Set.Ioc 0 1) := by
  have hc : Continuous (fun r => entryMass s m x y u (m y * r)) :=
    continuous_const.add (continuous_const.mul continuous_id')
  have hM : ContinuousOn (fun r => entryMean s m V x y u (m y * r)) (Set.Icc 0 1) :=
    (hc.continuousOn.inv₀ (fun r (hr : r ∈ Set.Icc (0 : ℝ) 1) =>
      (entryMass_pos hm hx hne u (mul_nonneg (hm y hy).le hr.1)).ne')).smul
        (continuous_const.add ((continuous_const.mul continuous_id').smul
          continuous_const)).continuousOn
  exact ((continuousOn_fractionalDrop hm hx hy hne hk θ T u).smul
    (hF.comp_continuousOn hM)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

include hm hx hy hne in
theorem fractionalDrop_nonneg (hg : ∀ v, 0 ≤ g v) (θ T : ℝ) (u : Bias) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ fractionalDrop s m g θ T x y u r := by
  rw [fractionalDrop]
  exact ite_nonneg (mul_nonneg (hm y hy).le (div_nonneg (hg _)
    (entryMass_pos hm hx hne u (mul_nonneg (hm y hy).le hr)).le)) le_rfl

include hm hx hy hne in
omit [CompleteSpace G] in
theorem norm_fractionalDrop_le (hg : ∀ v, 0 ≤ g v)
    (hC : 0 ≤ C) (hR : ∀ a, |R a| ≤ C) (θ T : ℝ) (u : Bias)
    {r : ℝ} (hr : 0 ≤ r) {Z : G} (hZ : ‖Z‖ ≤ 2) :
    ‖fractionalDrop s m (fun a => g a * R a) θ T x y u r • Z‖ ≤
      2 * C * fractionalDrop s m g θ T x y u r := by
  have he : fractionalDrop s m (fun a => g a * R a) θ T x y u r =
      fractionalDrop s m g θ T x y u r *
        R (-log (entryMass s m x y u (m y * r) * entryTime x y u ^ θ)) := by
    unfold fractionalDrop fractionalDensity
    split <;> ring
  have h := fractionalDrop_nonneg hm hx hy hne hg θ T u hr
  rw [he, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hR _) h) hZ (norm_nonneg _)
    (mul_nonneg h hC)).trans_eq (by ring)

variable (hg : Continuous g) (hg₀ : ∀ a, 0 ≤ g a) (hC : 0 ≤ C)
  (hR : ∀ a, |R a| ≤ C) (hV : ∀ z ∈ s, ‖V z‖ ≤ 1) (hF : Continuous F)
  (hF₀ : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 2)

include hm hx hy hne hg hg₀ hC hR hV hF₀ in
omit [CompleteSpace G] in
theorem norm_testedEntry_le (θ T : ℝ) (u : Bias) :
    ‖testedEntry s m (fun a => g a * R a) θ T x y V F u‖ ≤
      2 * C * entryDrop s m g θ T x y u := by
  rw [testedEntry_eq_fractional hm hy, ← integral_fractionalDrop hm hy, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrableOn_fractionalDrop hm hx hy hne hg θ T u).const_mul _) ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hr =>
    norm_fractionalDrop_le hm hx hy hne hg₀ hC hR θ T u hr.1.le
      (hF₀ _ (norm_entryMean_le hm hx hV hy hne u (mul_nonneg (hm y hy).le hr.1.le)))

include hm hx hy hne hg hg₀ hC hR hV hF hF₀ in
omit [CompleteSpace G] in
theorem integrable_testedEntry (hi : Integrable g) (hk : Continuous (fun a => g a * R a))
    (θ T : ℝ) :
    Integrable (testedEntry s m (fun a => g a * R a) θ T x y V F) biasMeasure := by
  have hM := hF.comp_stronglyMeasurable (stronglyMeasurable_entryMean s m V x y)
  have he := ((measurable_entryDensity s m hk θ x y).stronglyMeasurable.smul hM)
    |>.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (m y)))
  have ht : StronglyMeasurable (testedEntry s m (fun a => g a * R a) θ T x y V F) :=
    StronglyMeasurable.ite (measurableSet_lt (measurable_entryTime x y) measurable_const)
      he stronglyMeasurable_const
  exact ((integrable_entryDrop hm hx hy hne hg hi hg₀ θ T).const_mul _).mono'
    ht.aestronglyMeasurable (Eventually.of_forall
      (norm_testedEntry_le hm hx hy hne hg hg₀ hC hR hV hF₀ θ T))

end RemovableSingularityLean.OrderedLine
