/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Passing the higher integrability estimate to limits of signed tests

§4. Apply the estimate to a smooth approximation of the
absolute value. Its tangential gradient is dominated by that of the
signed test. Fatou on the left and dominated convergence on the right
preserve the exponent and the constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

variable {S U K : Set E3} {q M B : ℝ} {v : ℕ → E3 → ℝ} {u : E3 → ℝ}

private noncomputable def smoothAbs (δ t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + δ ^ 2) - δ

private theorem smoothAbs_derivative {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    ∃ c : ℝ, HasDerivAt (smoothAbs δ) c t ∧ |c| ≤ 1 := by
  have hp : 0 < t ^ 2 + δ ^ 2 := by positivity
  have h : HasDerivAt (fun s : ℝ => s ^ 2 + δ ^ 2) (2 * t) t := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      ((hasDerivAt_id t).pow 2).add_const (δ ^ 2)
  refine ⟨_, (h.sqrt hp.ne').sub_const δ, ?_⟩
  have ha : |t| ≤ Real.sqrt (t ^ 2 + δ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < 2 * Real.sqrt (t ^ 2 + δ ^ 2)),
    div_le_one (by positivity)]
  exact mul_le_mul_of_nonneg_left ha zero_le_two

private theorem smoothAbs_gradient {δ : ℝ} (hd : 0 < δ) (hs : embedded_surface S)
    {x : E3} (hx : x ∈ S) (hu : ContDiff ℝ 1 u) :
    ‖gapBaseGradient S (smoothAbs δ ∘ u) x‖ ≤ ‖gapBaseGradient S u x‖ := by
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨c,hc,hc'⟩ := smoothAbs_derivative hd (u x)
  have hu' := hu.differentiable one_ne_zero x
  have h := hc.comp_hasFDerivAt x hu'.hasFDerivAt
  have he : gradient (smoothAbs δ ∘ u) x = c • gradient u x := by
    rw [gradient, gradient, h.fderiv, map_smul]
  have hproj : gapBaseGradient S (smoothAbs δ ∘ u) x = c • gapBaseGradient S u x := by
    rw [higher_gradient_local hs hx hg h.differentiableAt, higher_gradient_local hs hx hg hu',
      he, real_inner_smul_right, smul_sub, smul_smul]
  rw [hproj, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hc'

private theorem smoothAbs_test {δ : ℝ} (hd : 0 < δ) (hu : ContDiff ℝ 1 u)
    (hk : HasCompactSupport u) (hU : tsupport u ⊆ U) :
    ContDiff ℝ 1 (smoothAbs δ ∘ u) ∧ HasCompactSupport (smoothAbs δ ∘ u) ∧
      tsupport (smoothAbs δ ∘ u) ⊆ U ∧ ∀ x, (smoothAbs δ ∘ u) x ∈ Icc 0 |u x| := by
  have h0 : smoothAbs δ 0 = 0 := by
    rw [smoothAbs, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hd.le, sub_self]
  have ht := tsupport_comp_subset h0 u
  have hf : ContDiff ℝ 1 (fun x => u x ^ 2 + δ ^ 2) := (hu.pow 2).add contDiff_const
  refine ⟨(hf.sqrt (fun x => by positivity)).sub contDiff_const,
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) ht, ht.trans hU, ?_⟩
  intro x
  change 0 ≤ Real.sqrt (u x ^ 2 + δ ^ 2) - δ ∧ Real.sqrt (u x ^ 2 + δ ^ 2) - δ ≤ |u x|
  refine ⟨sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))),
    sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)⟩
  rw [add_sq, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private theorem smoothAbs_limit {δ f : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : Tendsto δ atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 t)) :
    Tendsto (fun n => smoothAbs (δ n) (f n)) atTop (𝓝 t) := by
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq ht, sub_zero, smoothAbs]
    using ((hf.pow 2).add (hd.pow 2)).sqrt.sub hd

private theorem higher_gradient_off_compact (hk : IsCompact K)
    (hz : ∀ x ∈ S, x ∉ K → u x = 0) {x : E3} (hx : x ∈ S) (hxk : x ∉ K) :
    gapBaseGradient S u x = 0 := by
  have he : u =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (hk.isClosed.isOpen_compl.eventually_mem hxk).filter_mono nhdsWithin_le_nhds] with y hy hyk
    exact hz y hy hyk
  simp only [gapBaseGradient, gapTangentialGradient, gradientWithin, he.fderivWithin_eq_of_mem hx,
    fderivWithin_const_apply, map_zero, inner_zero_right, zero_smul, sub_zero]

private theorem higher_signed_energy_limit (hs : embedded_surface S) (hm : MeasurableSet S)
    (hq : 0 < q) (hu : ∀ x ∈ S, 0 ≤ u x) (hk : IsCompact K) (hks : K ⊆ S)
    (hv : ∀ n, ContDiff ℝ 1 (v n)) (hz : ∀ n, ∀ x ∈ S, x ∉ K → v n x = 0)
    (hb : ∀ n, ∀ x ∈ S, |v n x| ≤ B ∧ ‖gapBaseGradient S (v n) x‖ ≤ B)
    (hlim : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => (v n x, gapBaseGradient S (v n) x))
      atTop (𝓝 (u x, gapBaseGradient S u x))) :
    Tendsto (fun n => ∫⁻ x in S, E (‖gapBaseGradient S (v n) x‖ ^ q + |v n x| ^ q) ∂μ)
      atTop (𝓝 (∫⁻ x in S, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ)) := by
  have harea : μ K < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hk hks
    intro x hx
    obtain ⟨f,hf⟩ := hs x hx
    exact ⟨f,hf.1.of_le (by norm_num),hf.2⟩
  refine tendsto_lintegral_of_dominated_convergence'
    (K.indicator fun _ => E (B ^ q + B ^ q)) ?_ ?_ ?_ ?_
  · intro n
    have hg := (higher_gradient_continuous hs (hv n)).norm
    have hf : ContinuousOn (fun x => |v n x|) S := (hv n).continuous.abs.continuousOn
    exact ((hg.rpow_const (fun _ _ => Or.inr hq.le)).add
      (hf.rpow_const (fun _ _ => Or.inr hq.le))).aemeasurable hm |>.ennreal_ofReal
  · intro n
    filter_upwards [ae_restrict_mem hm] with x hx
    by_cases hxk : x ∈ K
    · rw [indicator_of_mem hxk]
      obtain ⟨hf,hg⟩ := hb n x hx
      exact ENNReal.ofReal_le_ofReal (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hg hq.le)
        (Real.rpow_le_rpow (abs_nonneg _) hf hq.le))
    · rw [higher_gradient_off_compact hk (hz n) hx hxk, hz n x hx hxk, norm_zero, abs_zero,
        Real.zero_rpow hq.ne', zero_add, ENNReal.ofReal_zero]
      exact zero_le
  · rw [lintegral_indicator hk.measurableSet, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((Measure.restrict_le_self K).trans_lt harea).ne
  filter_upwards [ae_restrict_mem hm, hlim] with x hx hl
  have hf : Tendsto (fun n => |v n x|) atTop (𝓝 (u x)) := by
    simpa only [abs_of_nonneg (hu x hx)] using hl.fst_nhds.abs
  exact ENNReal.tendsto_ofReal ((hl.snd_nhds.norm.rpow_const (Or.inr hq.le)).add
    (hf.rpow_const (Or.inr hq.le)))

/-- The nonnegative C¹ estimate passes unchanged to a nonnegative function
whose value and tangential gradient are a.e. limits of uniformly bounded
signed C¹ tests supported on the surface in one common compact set. -/
theorem higher_of_jet_limit (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hq : 0 < q)
    (hhi : ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x) →
      (∫⁻ x in S ∩ U, E ((1 + gapBaseCurvature S x) ^ q * φ x ^ q) ∂μ) ≤
        E M * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S φ x‖ ^ q + φ x ^ q) ∂μ))
    (hu : ∀ x ∈ S, 0 ≤ u x) (hk : IsCompact K) (hks : K ⊆ S)
    (hv : ∀ n, ContDiff ℝ 1 (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ U)
    (hz : ∀ n, ∀ x ∈ S, x ∉ K → v n x = 0)
    (hb : ∀ n, ∀ x ∈ S, |v n x| ≤ B ∧ ‖gapBaseGradient S (v n) x‖ ≤ B)
    (hlim : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => (v n x, gapBaseGradient S (v n) x))
      atTop (𝓝 (u x, gapBaseGradient S u x))) :
    (∫⁻ x in S ∩ U, E ((1 + gapBaseCurvature S x) ^ q * u x ^ q) ∂μ) ≤
      E M * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) := by
  have hm : MeasurableSet S := by
    have he : closure S ∩ U = S := Subset.antisymm hp.2 (subset_inter subset_closure hp.1)
    rw [← he]
    exact isClosed_closure.measurableSet.inter ho.measurableSet
  simp only [inter_eq_self_of_subset_left hp.1] at hhi ⊢
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  let φ := fun n => smoothAbs (δ n) ∘ v n
  let F := fun n x => E ((1 + gapBaseCurvature S x) ^ q * φ n x ^ q)
  let R := fun n x => E (‖gapBaseGradient S (v n) x‖ ^ q + |v n x| ^ q)
  have hφ (n) : ContDiff ℝ 1 (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ U ∧
      ∀ x, φ n x ∈ Icc 0 |v n x| :=
    smoothAbs_test (hd n) (hv n).1 (hv n).2.1 (hv n).2.2
  have hF (n) : AEMeasurable (F n) ((μ).restrict S) := by
    have hc : ContinuousOn (fun x => 1 + gapBaseCurvature S x) S :=
      continuousOn_const.add (continuousOn_gapBaseCurvature hs)
    exact ((hc.rpow_const (fun _ _ => Or.inr hq.le)).mul
      ((hφ n).1.continuous.continuousOn.rpow_const (fun _ _ => Or.inr hq.le))).aemeasurable hm
        |>.ennreal_ofReal
  have hR := higher_signed_energy_limit hs hm hq hu hk hks (fun n => (hv n).1) hz hb hlim
  calc
    _ ≤ ∫⁻ x in S, liminf (fun n => F n x) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm, hlim] with x hx hl
      have ht : Tendsto (fun n => φ n x) atTop (𝓝 (u x)) :=
        smoothAbs_limit (hu x hx) tendsto_one_div_add_atTop_nhds_zero_nat hl.fst_nhds
      exact (ENNReal.tendsto_ofReal ((ht.rpow_const (Or.inr hq.le)).const_mul
        ((1 + gapBaseCurvature S x) ^ q))).liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ x in S, F n x ∂μ) atTop := lintegral_liminf_le' hF
    _ ≤ liminf (fun n => E M * (∫⁻ x in S, R n x ∂μ)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      obtain ⟨hc,hk',ht,hn⟩ := hφ n
      refine (hhi (φ n) hc hk' ht (fun x => (hn x).1)).trans ?_
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with x hx
      exact ENNReal.ofReal_le_ofReal (add_le_add (Real.rpow_le_rpow (norm_nonneg _)
        (smoothAbs_gradient (hd n) hs hx (hv n).1) hq.le)
        (Real.rpow_le_rpow (hn x).1 (hn x).2 hq.le))
    _ = _ := (ENNReal.Tendsto.const_mul hR (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

end RemovableSingularityLean.OneSidedCurvature
