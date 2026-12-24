/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rays in a mass rectangle

For `massrect` we implement the area substitution as two ordinary
one-dimensional changes of variable with Fubini in between. First fix
the horizontal coordinate and replace the vertical coordinate by
the sum. At fixed sum use the horizontal fraction as the parameter.
-/

public section

open MeasureTheory Real
open scoped ENNReal Classical

namespace RemovableSingularityLean.OrderedLine

variable {g : ℝ → ℝ} {a b h w d : ℝ}

/-- The ray parameter at a given level selects a point in the mass plane.
The coordinate sum is `exp (-v) / d`, with `d = t ^ θ`. -/
@[expose] noncomputable def rayWindow (I J : Set ℝ) (d l : ℝ) : Set ℝ :=
  {v | l * (exp (-v) / d) ∈ I ∧ exp (-v) / d - l * (exp (-v) / d) ∈ J}

theorem measurableSet_rayWindow {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (d l : ℝ) : MeasurableSet (rayWindow I J d l) := by
  have hf : Measurable (fun v => exp (-v) / d) := measurable_id.neg.exp.div_const d
  exact (hI.preimage (measurable_const.mul hf)).inter
    (hJ.preimage (hf.sub (measurable_const.mul hf)))

/-- A logarithmic substitution on the positive half-line. -/
theorem integral_log_mass (hg : Integrable g) (hd : 0 < d) :
    IntegrableOn (fun s => g (-log (s * d)) / s) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), g (-log (s * d)) / s) = ∫ v, g v := by
  let f := fun s => -log (s * d)
  have he : f '' Set.Ioi 0 = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ⟨exp (-v) / d, div_pos (exp_pos _) hd, ?_⟩
    rw [show f (exp (-v) / d) = -log (exp (-v) / d * d) by rfl,
      div_mul_cancel₀ _ hd.ne', log_exp, neg_neg]
  have ha : AntitoneOn f (Set.Ioi 0) := fun s hs _ _ h =>
    neg_le_neg (log_le_log (mul_pos hs hd) (mul_le_mul_of_nonneg_right h hd.le))
  have hh (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) :
      HasDerivWithinAt f (-s⁻¹) (Set.Ioi 0) s := by
    have h := (((hasDerivAt_id' s).mul_const d).log (mul_pos hs hd).ne').neg
    rw [mul_div_mul_right _ _ hd.ne', one_div] at h
    exact h.hasDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi hh ha g).mp hg.integrableOn
  have hi' := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hh ha g
  rw [he, setIntegral_univ] at hi'
  simp only [neg_neg, smul_eq_mul, inv_mul_eq_div, f] at hi hi'
  exact ⟨hi, hi'.symm⟩

private theorem translate_vertical (F : ℝ → ℝ) (hb : 0 < b) (hh : 0 ≤ h)
    {r : ℝ} (hr : 0 < r) :
    (∫ q in Set.Ioc b (b + h), F (r + q)) =
      ∫ s in Set.Ioi (0 : ℝ), if s - r ∈ Set.Ioc b (b + h) then F s else 0 := by
  let S := {s | s - r ∈ Set.Ioc b (b + h)}
  have hm : MeasurableSet S := measurableSet_Ioc.preimage (measurable_id.sub measurable_const)
  have he : Set.Ioi 0 ∩ S = Set.Ioc (r + b) (r + (b + h)) := by
    ext s
    simp only [S, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioc]
    exact ⟨fun h => ⟨by linarith only [h.2.1], by linarith only [h.2.2]⟩,
      fun h => ⟨by linarith only [h.1, hr, hb], by linarith only [h.1], by linarith only [h.2]⟩⟩
  have hl := le_add_of_nonneg_right (a := b) hh
  have hi : (fun s => if s - r ∈ Set.Ioc b (b + h) then F s else 0) = S.indicator F := by
    ext s
    by_cases hs : s ∈ S
    · exact (ite_eq_left (show s - r ∈ Set.Ioc b (b + h) from hs)).trans
        (Set.indicator_of_mem hs F).symm
    · exact (ite_eq_right (show s - r ∉ Set.Ioc b (b + h) from hs)).trans
        (Set.indicator_of_notMem hs F).symm
  rw [hi]
  rw [setIntegral_indicator hm, he, ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_of_le (add_le_add_right hl r)]

private theorem horizontal_fraction {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hi : I ⊆ Set.Ioi 0) (hj : J ⊆ Set.Ioi 0) {s : ℝ} (hs : 0 < s) (M : ℝ) :
    (∫ r in I, if s - r ∈ J then M / s else 0) =
      ∫ l in Set.Ioc (0 : ℝ) 1, if l * s ∈ I ∧ s - l * s ∈ J then M else 0 := by
  let B := {r | s - r ∈ J}
  let H := (I ∩ B).indicator (fun _ => M / s)
  have hb : MeasurableSet B := hJ.preimage (measurable_const.sub measurable_id)
  have he : Set.Ioc 0 s ∩ (I ∩ B) = I ∩ B := by
    refine Set.inter_eq_self_of_subset_right fun r hr => ?_
    have hp : 0 < s - r := hj hr.2
    exact ⟨hi hr.1, (sub_pos.mp hp).le⟩
  have hf : (∫ r in I, if s - r ∈ J then M / s else 0) = ∫ r in Set.Ioc 0 s, H r := by
    change (∫ r in I, B.indicator (fun _ => M / s) r) = _
    rw [setIntegral_indicator hb, show H = (I ∩ B).indicator (fun _ => M / s) by rfl,
      setIntegral_indicator (hI.inter hb), he]
  have ht := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) H hs.ne'
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hs.le, smul_eq_mul] at ht
  rw [hf, ← mul_inv_cancel_left₀ hs.ne' (∫ r in Set.Ioc 0 s, H r), ← ht, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun l _ => ?_
  have hmem : s * l ∈ I ∩ B ↔ l * s ∈ I ∧ s - l * s ∈ J := by
    rw [mul_comm s l]
    rfl
  unfold H
  rw [Set.indicator]
  split
  next h => rw [ite_eq_left (hmem.mp h), mul_div_cancel₀ _ hs.ne']
  next h => rw [ite_eq_right (mt hmem.mpr h), mul_zero]


private theorem integrate_mass_rectangle {M : ℝ → ℝ} (hM : IntegrableOn M (Set.Ioi 0))
    (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h) (w : ℝ) :
    let I := Set.Ioc a (a + w)
    let J := Set.Ioc b (b + h)
    let F := fun l s => if l * s ∈ I ∧ s - l * s ∈ J then M s else 0
    IntegrableOn (fun l => ∫ s in Set.Ioi (0 : ℝ), F l s) (Set.Ioc 0 1) ∧
      (∫ r in I, ∫ q in J, M (r + q) / (r + q)) =
        ∫ l in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioi (0 : ℝ), F l s := by
  intro I J F
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  let ν := (volume : Measure ℝ).restrict I
  let ρ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have hi : I ⊆ Set.Ioi 0 := fun _ h => ha.trans h.1
  have hj : J ⊆ Set.Ioi 0 := fun _ h => hb.trans h.1
  have hM' : Integrable M μ := hM
  have hf : Integrable (Function.uncurry F) (ρ.prod μ) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ∈ I ∧ p.2 - p.1 * p.2 ∈ J} :=
      (measurableSet_Ioc.preimage (measurable_fst.mul measurable_snd)).inter
        (measurableSet_Ioc.preimage (measurable_snd.sub (measurable_fst.mul measurable_snd)))
    refine ((hM'.comp_snd ρ).indicator hm).congr (Filter.Eventually.of_forall fun p => ?_)
    by_cases h : p.1 * p.2 ∈ I ∧ p.2 - p.1 * p.2 ∈ J
    · simp [Set.indicator, F, h, Function.uncurry]
    · simp [Set.indicator, F, h, Function.uncurry]
  let G := fun r s => if s - r ∈ J then M s / s else 0
  have hg : Integrable (Function.uncurry G) (ν.prod μ) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ J} :=
      measurableSet_Ioc.preimage (measurable_snd.sub measurable_fst)
    have hme : AEStronglyMeasurable (Function.uncurry G) (ν.prod μ) := by
      refine (((hM'.comp_snd ν).aestronglyMeasurable.mul
        (measurable_snd.inv.aestronglyMeasurable)).indicator hm).congr
        (Filter.Eventually.of_forall fun p => ?_)
      by_cases h : p.2 - p.1 ∈ J <;> simp [G, Function.uncurry, Set.indicator, h, div_eq_mul_inv]
    have hν : ∀ᵐ p : ℝ × ℝ ∂ν.prod μ, p.1 ∈ I :=
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Ioc)
    refine ((hM'.comp_snd ν).norm.div_const a).mono' hme (hν.mono fun p hp => ?_)
    change ‖G p.1 p.2‖ ≤ ‖M p.2‖ / a
    unfold G
    split
    next h =>
      have hl := (show a < p.1 from hp.1).trans (sub_pos.mp (hj h))
      rw [norm_div, Real.norm_of_nonneg (ha.trans hl).le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) ha hl.le
    next => rw [norm_zero]; exact div_nonneg (norm_nonneg _) ha.le
  refine ⟨hf.integral_prod_left, ?_⟩
  have he : (∫ r in I, ∫ q in J, M (r + q) / (r + q)) = ∫ r, ∫ s, G r s ∂μ ∂ν :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      translate_vertical (fun s => M s / s) hb hh (hi hr)
  rw [he, integral_integral_swap hg, integral_integral_swap hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  convert horizontal_fraction measurableSet_Ioc measurableSet_Ioc hi hj hs (M s) using 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    unfold G
    split_ifs <;> rfl
  · refine setIntegral_congr_fun measurableSet_Ioc fun l _ => ?_
    unfold F
    split_ifs <;> rfl

private theorem ray_to_level (hg : Integrable g) (hd : 0 < d) {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (l : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ),
      if l * s ∈ I ∧ s - l * s ∈ J then g (-log (s * d)) / s else 0) =
      ∫ v in rayWindow I J d l, g v := by
  have h := integral_log_mass (hg.indicator (measurableSet_rayWindow hI hJ d l)) hd
  rw [integral_indicator (measurableSet_rayWindow hI hJ d l)] at h
  refine Eq.trans ?_ h.2
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have he : -log (s * d) ∈ rayWindow I J d l ↔ l * s ∈ I ∧ s - l * s ∈ J := by
    simp only [rayWindow, Set.mem_ofPred_eq, neg_neg, exp_log (mul_pos hs hd),
      mul_div_cancel_right₀ _ hd.ne']
  by_cases hm : -log (s * d) ∈ rayWindow I J d l
  · rw [Set.indicator_of_mem hm, ite_eq_left (he.mp hm)]
  · rw [Set.indicator_of_notMem hm, zero_div, ite_eq_right (mt he.mpr hm)]


private theorem translate_rectangle (F : ℝ → ℝ) (a b : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (∫ p in Set.Ioc 0 w, ∫ q in Set.Ioc 0 h, F (a + b + p + q)) =
      ∫ r in Set.Ioc a (a + w), ∫ z in Set.Ioc b (b + h), F (r + z) := by
  have he (p : ℝ) : (∫ q in Set.Ioc 0 h, F (a + b + p + q)) =
      ∫ z in Set.Ioc b (b + h), F ((a + p) + z) := by
    have hu := intervalIntegral.integral_comp_add_left (a := 0) (b := h)
      (fun z => F ((a + p) + z)) b
    rw [add_zero, intervalIntegral.integral_of_le hh,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hh)] at hu
    simp_rw [show ∀ q : ℝ, a + b + p + q = a + p + (b + q) from fun q => by ring]
    exact hu
  simp_rw [he]
  have hu := intervalIntegral.integral_comp_add_left (a := 0) (b := w)
    (fun r => ∫ z in Set.Ioc b (b + h), F (r + z)) a
  rw [add_zero, intervalIntegral.integral_of_le hw,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hw)] at hu
  exact hu

/-- The area integral with density `g / σ²` becomes ordinary Lebesgue
integration of `g` over the logarithmic windows along the rays. -/
theorem mass_rectangle_ray_formula (hg : Integrable g) (hd : 0 < d)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    let I := Set.Ioc a (a + w)
    let J := Set.Ioc b (b + h)
    let F := fun l => ∫ v in rayWindow I J d l, g v
    IntegrableOn F (Set.Ioc 0 1) ∧
      (∫ p in Set.Ioc 0 w, ∫ q in Set.Ioc 0 h,
        g (-log ((a + b + p + q) * d)) / (a + b + p + q) ^ 2) = ∫ l in Set.Ioc 0 1, F l := by
  intro I J F
  have he := integrate_mass_rectangle (integral_log_mass hg hd).1 ha hb hh w
  dsimp only at he
  have hl (l : ℝ) : (∫ s in Set.Ioi (0 : ℝ),
      if l * s ∈ I ∧ s - l * s ∈ J then g (-log (s * d)) / s else 0) = F l := by
    refine Eq.trans ?_ (ray_to_level hg hd (I := I) (J := J) measurableSet_Ioc measurableSet_Ioc l)
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    split_ifs <;> rfl
  refine ⟨?_, ?_⟩
  · refine he.1.congr_fun (fun l _ => ?_) measurableSet_Ioc
    refine Eq.trans ?_ (hl l)
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    split_ifs <;> rfl
  refine Eq.trans ?_ (he.2.trans ?_)
  swap
  · refine setIntegral_congr_fun measurableSet_Ioc fun l _ => ?_
    refine Eq.trans ?_ (hl l)
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    split_ifs <;> rfl
  have hf := translate_rectangle (fun s => g (-log (s * d)) / s / s) a b hw hh
  simpa only [← div_mul_eq_div_div, ← sq] using hf

end RemovableSingularityLean.OrderedLine
