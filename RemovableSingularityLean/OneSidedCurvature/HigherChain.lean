/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
import RemovableSingularityLean.LocalGeometry.GraphUniform
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak differentiation of powers of the curvature weight

§4. Smooth the two entries on an interior
disk. Uniform convergence controls the coefficients in the classical
chain rule, and strong L² convergence passes both pairings to the limit.
The given L⁴ bounds on the weak partials then give L⁴ bounds on the
new partials. The base of every real power is bounded below by one.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter Metric LocalGeometry
open scoped ENNReal ContDiff Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ
local notation "μ" => fun r : ℝ => volume.restrict (B r)

variable {r R : ℝ}

private theorem higher_chain_uniform {u : ℕ → Plane → ℝ} {a : Plane → ℝ}
    (hu : ∀ n, ContinuousOn (u n) (K r)) (ha : ContinuousOn a (K r))
    (ht : TendstoUniformlyOn u a atTop (K r)) :
    Tendsto (fun n => eLpNorm (u n - a) 2 (μ r)) atTop (𝓝 0) := by
  have hm : μ r univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  have hc := ENNReal.rpow_ne_top_of_nonneg
    (by positivity : 0 ≤ (2 : ℝ≥0∞).toReal⁻¹) hm
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := ENNReal.exists_nnreal_pos_mul_lt hc hε.ne'
  rw [mul_comm] at he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ (by exact_mod_cast hδ)] with n hn
  have hd := ((hu n).sub ha).mono (ball_subset_closedBall (x := (0 : Plane)) (ε := r))
  rw [← ENNReal.ofReal_coe_nnreal] at he
  refine (eLpNorm_le_of_ae_bound (hd.aestronglyMeasurable measurableSet_ball) ?_).trans he.le
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm (u n x)] using
    (hn x (ball_subset_closedBall hx)).le

private theorem higher_chain_pairing {u w : ℕ → Plane → ℝ} {a g : Plane → ℝ}
    (hu : ∀ n, ContinuousOn (u n) (K r)) (ha : ContinuousOn a (K r))
    (ht : TendstoUniformlyOn u a atTop (K r))
    (hw : ∀ n, MemLp (w n) 2 (μ r)) (hg : MemLp g 2 (μ r))
    (hl : Tendsto (fun n => eLpNorm (w n - g) 2 (μ r)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in B r, u n x * w n x) atTop (𝓝 (∫ x in B r, a x * g x)) := by
  have hp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u (fun n => jo_disk_memLp (hu n) 2)
    a (jo_disk_memLp ha 2)).mpr (higher_chain_uniform hu ha ht)
  have hq := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hw g hg).mpr hl
  have he {f b : Plane → ℝ} (hf : MemLp f 2 (μ r)) (hb : MemLp b 2 (μ r)) :
      ⟪hf.toLp f, hb.toLp b⟫ = ∫ x in B r, f x * b x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hb.coeFn_toLp] with x hx hx'
    rw [Real.inner_apply, hx, hx']
  simpa only [he] using hp.inner (𝕜 := ℝ) hq

variable {F : ℝ × ℝ → ℝ} {p : Plane → ℝ × ℝ} {ψ g h : Plane → ℝ}

private theorem higher_pair_split (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (a b : ℝ) :
    D F q (a, b) = D F q (1, 0) * a + D F q (0, 1) * b := by
  rw [show (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]

private theorem higher_pair_integral (hF : ContDiff ℝ 1 F) (hp : ContinuousOn p (K r))
    (hψ : Continuous ψ) (hg : MemLp g 2 (μ r)) (hh : MemLp h 2 (μ r)) :
    (∫ x in B r, D F (p x) (g x, h x) * ψ x) =
      (∫ x in B r, (ψ x * D F (p x) (1, 0)) * g x) +
      (∫ x in B r, (ψ x * D F (p x) (0, 1)) * h x) := by
  have hc (z : ℝ × ℝ) : ContinuousOn (fun x => ψ x * D F (p x) z) (K r) :=
    hψ.continuousOn.mul (((hF.continuous_fderiv one_ne_zero).comp_continuousOn hp).clm_apply
      continuousOn_const)
  have hi {w : Plane → ℝ} (hw : MemLp w 2 (μ r)) (z : ℝ × ℝ) :
      IntegrableOn (fun x => (ψ x * D F (p x) z) * w x) (B r) :=
    jo_disk_integrable (by norm_num) hw (hc z)
  rw [← integral_add (hi hg (1, 0)) (hi hh (0, 1))]
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  rw [higher_pair_split]
  ring

private theorem higher_pair_limit {P : ℕ → Plane → ℝ × ℝ} {u w : ℕ → Plane → ℝ}
    (hF : ContDiff ℝ 1 F) (hp : ContinuousOn p (K r))
    (hP : ∀ n, ContinuousOn (P n) (K r)) (ht : TendstoUniformlyOn P p atTop (K r))
    (hu : ∀ n, MemLp (u n) 2 (μ r)) (hg : MemLp g 2 (μ r))
    (hu' : Tendsto (fun n => eLpNorm (u n - g) 2 (μ r)) atTop (𝓝 0))
    (hw : ∀ n, MemLp (w n) 2 (μ r)) (hh : MemLp h 2 (μ r))
    (hw' : Tendsto (fun n => eLpNorm (w n - h) 2 (μ r)) atTop (𝓝 0))
    (hψ : Continuous ψ) :
    Tendsto (fun n => ∫ x in B r, D F (P n x) (u n x, w n x) * ψ x) atTop
      (𝓝 (∫ x in B r, D F (p x) (g x, h x) * ψ x)) := by
  let A := fun (z : ℝ × ℝ) (q : ℝ × ℝ × ℝ) => q.1 * D F q.2 z
  have hc (z) : Continuous (A z) :=
    continuous_fst.mul (((hF.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
      continuous_const)
  have hψ' : TendstoUniformlyOn (fun _ : ℕ => ψ) ψ atTop (K r) :=
    fun d hd => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hd
  have hlim (z) := graph_uniform_compact (graph_uniform_pair hψ' ht)
    (isCompact_closedBall _ _) (hψ.continuousOn.prodMk hp) (hc z)
  have hi (z) (n) := (hc z).comp_continuousOn (hψ.continuousOn.prodMk (hP n))
  have hj (z) := (hc z).comp_continuousOn (hψ.continuousOn.prodMk hp)
  have h₁ := higher_chain_pairing (hi (1, 0)) (hj _) (hlim _) hu hg hu'
  have h₂ := higher_chain_pairing (hi (0, 1)) (hj _) (hlim _) hw hh hw'
  rw [higher_pair_integral hF hp hψ hg hh]
  exact (h₁.add h₂).congr fun n => (higher_pair_integral hF (hP n) hψ (hu n) (hw n)).symm

private theorem higher_pair_ibp {u w : Plane → ℝ} (hF : ContDiff ℝ 1 F)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (v : Plane)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B r) :
    (∫ x in B r, D F (u x, w x) (D u x v, D w x v) * ψ x) =
      -(∫ x in B r, F (u x, w x) * D ψ x v) := by
  let P := fun x => (u x, w x)
  have hc : ContDiff ℝ 1 (F ∘ P) :=
    hF.comp ((hu.of_le (by simp)).prodMk (hw.of_le (by simp)))
  have he := jo_disk_ibp (fun x _ => hc.contDiffAt (x := x)) v hψ hs ht
  refine Eq.trans ?_ (he.trans ?_)
  · refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    have hd := (hF.differentiable one_ne_zero (P x)).hasFDerivAt.comp x
      (((hu.differentiable (by simp) x).hasFDerivAt).prodMk
        (hw.differentiable (by simp) x).hasFDerivAt)
    rw [smul_eq_mul, mul_comm, hd.fderiv]
    rfl
  · congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    exact mul_comm _ _

variable {a b : Plane → ℝ} {da db : Fin 2 → Plane → ℝ}

/-- The interior weak chain rule for a C¹ function of two real entries,
with the same compact C¹ tests used to define their partial derivatives. -/
theorem higher_weak_pair (hF : ContDiff ℝ 1 F) (hr : 0 < r) (hrR : r < R)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (da i) 4 (μ R)) (hdb : ∀ i, MemLp (db i) 4 (μ R))
    (hwa : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, da i x * ψ x) = -(∫ x in B R, a x * D ψ x (e i)))
    (hwb : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, db i x * ψ x) = -(∫ x in B R, b x * D ψ x (e i))) :
    let p := fun x => (a x, b x)
    let g := fun i x => D F (p x) (da i x, db i x)
    ContinuousOn (fun x => F (p x)) (K r) ∧ ∀ i, MemLp (g i) 4 (μ r) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
        (∫ x in B r, g i x * ψ x) = -(∫ x in B r, F (p x) * D ψ x (e i)) := by
  intro p g
  have hp : ContinuousOn p (K r) := (ha.prodMk hb).mono (closedBall_subset_ball hrR)
  have hfp := hF.continuous.comp_continuousOn hp
  refine ⟨hfp, ?_⟩
  intro i
  have hsub : μ r ≤ μ R := Measure.restrict_mono_set _ (ball_subset_ball hrR.le)
  have h₁ := (hda i).mono_measure hsub
  have h₂ := (hdb i).mono_measure hsub
  constructor
  · have hm (v : ℝ × ℝ) : MemLp (fun x => D F (p x) v) ∞ (μ r) :=
      jo_disk_memLp (((hF.continuous_fderiv one_ne_zero).comp_continuousOn hp).clm_apply
        continuousOn_const) ∞
    have he : g i = fun x => D F (p x) (1, 0) * da i x + D F (p x) (0, 1) * db i x :=
      funext fun _ => higher_pair_split _ _ _ _
    rw [he]
    exact ((hm (1, 0)).mul h₁ (r := 4)).add ((hm (0, 1)).mul h₂)
  intro ψ hψ hs ht
  obtain ⟨u, hu, hua, hdu⟩ := exists_weak_smooth_approximation hr hrR ha hda hwa
  obtain ⟨w, hw, hwb', hdw⟩ := exists_weak_smooth_approximation hr hrR hb hdb hwb
  let P := fun n x => (u n x, w n x)
  have hP (n) : ContinuousOn (P n) (K r) :=
    ((hu n).continuous.prodMk (hw n).continuous).continuousOn
  have htP := graph_uniform_pair hua hwb'
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
      MemLp (fun x => D f x (e i)) 2 (μ r) :=
    jo_disk_memLp ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
  have hl := higher_pair_limit hF hp hP htP (fun n => hd (hu n))
    (h₁.mono_exponent (by norm_num)) (hdu i).2 (fun n => hd (hw n))
    (h₂.mono_exponent (by norm_num)) (hdw i).2 hψ.continuous
  have hφ : MemLp (fun x => D ψ x (e i)) 2 (μ r) :=
    jo_disk_memLp ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn 2
  have hlim := higher_chain_pairing (fun n => hF.continuous.comp_continuousOn (hP n)) hfp
    (graph_uniform_compact htP (isCompact_closedBall _ _) hp hF.continuous)
    (fun _ => hφ) hφ (by simp)
  exact tendsto_nhds_unique (hl.congr fun n => higher_pair_ibp hF (hu n) (hw n) (e i) hψ hs ht)
    hlim.neg

private theorem higher_power_derivative (α : ℝ) :
    let V := fun q : ℝ × ℝ => Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2)
    let H := fun q => V q ^ α
    ContDiff ℝ 1 H ∧ ∀ q z : ℝ × ℝ,
      D H q z = α * V q ^ (α - 2) * (q.1 * z.1 + q.2 * z.2) := by
  intro V H
  let W := fun q : ℝ × ℝ => 1 + q.1 ^ 2 + q.2 ^ 2
  have hw (q) : 0 < W q := by unfold W; positivity
  have hv (q) (p : ℝ) : V q ^ p = W q ^ (p / 2) := by
    change Real.sqrt (W q) ^ p = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hw q).le]
    congr 1
    ring
  have he : H = fun q => W q ^ (α / 2) := funext fun q => hv q α
  have hc : ContDiff ℝ 1 W :=
    (contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)
  rw [he]
  refine ⟨hc.rpow_const_of_ne (fun q => (hw q).ne'), ?_⟩
  intro q z
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hd := (((ha.pow 2).const_add 1).fun_add (hb.pow 2)).rpow_const (p := α / 2)
    (Or.inl (hw q).ne')
  rw [show D (fun q => W q ^ (α / 2)) q = _ from hd.fderiv, hv,
    show (α - 2) / 2 = α / 2 - 1 by ring]
  change α / 2 * W q ^ (α / 2 - 1) *
    ((2 • q.1 ^ (1 : ℕ)) * z.1 + (2 • q.2 ^ (1 : ℕ)) * z.2) = _
  rw [two_smul, two_smul, pow_one, pow_one]
  ring

/-- All real powers of the positive weight have weak L⁴ derivatives on
every interior disk, including the inverse square used in the one-form. -/
theorem higher_weak_power (α : ℝ) (hr : 0 < r) (hrR : r < R)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (da i) 4 (μ R)) (hdb : ∀ i, MemLp (db i) 4 (μ R))
    (hwa : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, da i x * ψ x) = -(∫ x in B R, a x * D ψ x (e i)))
    (hwb : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, db i x * ψ x) = -(∫ x in B R, b x * D ψ x (e i))) :
    let V := fun x => Real.sqrt (1 + a x ^ 2 + b x ^ 2)
    let g := fun i x => α * V x ^ (α - 2) * (a x * da i x + b x * db i x)
    ContinuousOn (fun x => V x ^ α) (K r) ∧ ∀ i, MemLp (g i) 4 (μ r) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
        (∫ x in B r, g i x * ψ x) = -(∫ x in B r, V x ^ α * D ψ x (e i)) := by
  obtain ⟨hc, hd⟩ := higher_power_derivative α
  have h := higher_weak_pair hc hr hrR ha hb hda hdb hwa hwb
  simpa only [hd] using h

end RemovableSingularityLean.OneSidedCurvature
