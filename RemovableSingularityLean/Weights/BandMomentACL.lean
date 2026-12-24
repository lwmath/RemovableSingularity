/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Absolute continuity on the active rays of the trace

§7. Localize the components of the field in the polar plane.
A single subsequence of smooth approximations controls the radial
derivative in L¹ on almost every slice. Uniform convergence then gives
the endpoint values for each stopping time, including the cut point.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry Filter
open scoped ENNReal ContDiff Topology

local notation "Q" => ℝ × ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)

theorem band_moment_slice_limit {y g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hi : Integrable g) {u G : ℕ → ℝ → ℝ}
    (hG : ∀ n, Integrable (G n))
    (hu : ∀ t ∈ Icc a b, Tendsto (fun n => u n t) atTop (𝓝 (y t)))
    (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivAt (u n) (G n t) t)
    (hlim : Tendsto (fun n => ∫ t, ‖G n t - g t‖) atTop (𝓝 0)) :
    AbsolutelyContinuousOnInterval y a b ∧
      ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt y (g t) t := by
  let F := fun t => (∫ v in a..t, g v) + y a
  have he : EqOn F y (Icc a b) := by
    intro t ht
    have hu' := (hu t ht).sub (hu a (left_mem_Icc.mpr hab))
    have ha : Tendsto (fun n => u n t - u n a) atTop (𝓝 (∫ v in a..t, g v)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
      have hh (n : ℕ) : ∀ v ∈ uIcc a t, HasDerivAt (u n) (G n v) v := by
        rw [uIcc_of_le ht.1]
        exact fun v hv => hd n v ⟨hv.1,hv.2.trans ht.2⟩
      have h₁ : IntervalIntegrable (G n) volume a t := (hG n).intervalIntegrable
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (hh n) h₁,
        ← intervalIntegral.integral_sub h₁ hi.intervalIntegrable,
        intervalIntegral.integral_of_le ht.1]
      exact (norm_integral_le_integral_norm _).trans (integral_mono_measure
        Measure.restrict_le_self (Eventually.of_forall fun _ => norm_nonneg _)
        ((hG n).sub hi).norm)
    exact (sub_eq_iff_eq_add.mp (tendsto_nhds_unique hu' ha)).symm
  have hi' : IntervalIntegrable g volume a b := hi.intervalIntegrable
  constructor
  · have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => y a) a b :=
      contDiffOn_const.absolutelyContinuousOnInterval
    exact ((hi'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add hc).congr
      (by rw [uIcc_of_le hab]; exact he)
  filter_upwards [hi'.ae_hasDerivAt_integral] with t ht ht'
  have hf : HasDerivAt F (g t) t :=
    (ht (by rw [uIcc_of_le hab]; exact mem_Icc_of_Ioo ht') a left_mem_uIcc).add_const _
  exact (hf.congr_of_eventuallyEq
    (mem_of_superset (Icc_mem_nhds ht'.1 ht'.2) fun _ hx => he.symm hx))

theorem band_moment_slice_subseq {W : ℕ → Q → ℝ}
    (hi : ∀ n, Integrable (W n) (volume.prod volume))
    (hl : Tendsto (fun n => eLpNorm (W n) 1 (volume.prod volume)) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ θ : ℝ, Tendsto (fun n => ∫ t, ‖W (j n) (t,θ)‖) atTop (𝓝 0) := by
  let H := fun n θ => ∫ t, ‖W n (t,θ)‖
  have hh (n) : Integrable (H n) := (hi n).integral_norm_prod_right
  have hs : TendstoInMeasure volume H atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    refine hl.congr fun n => ?_
    have he : (fun θ => ‖H n θ‖) = H n := funext fun θ => by
      rw [Real.norm_of_nonneg (show 0 ≤ H n θ from integral_nonneg fun _ => norm_nonneg _)]
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm (hh n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi n),
      ← ofReal_integral_norm_eq_lintegral_eNorm (hh n), he,
      integral_prod_symm _ (hi n).norm]
  exact hs.exists_seq_tendsto_ae

private theorem band_moment_disk_slice {z : Plane → ℝ} {g : Fin 2 → Plane → ℝ}
    (hc : ContinuousOn z (B 6))
    (hi : ∀ i, MemLp (g i) 4 (volume.restrict (B 6)))
    (hw : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B 6 →
      (∫ x in B 6, g i x * ψ x) = -(∫ x in B 6, z x * fderiv ℝ ψ x (e i))) :
    ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∀ y : ℝ → ℝ, (∀ t ∈ Icc a b, z !₂[t,θ] = y t) →
        AbsolutelyContinuousOnInterval y a b ∧
        ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt y (g 0 !₂[t,θ]) t := by
  let L : Plane ≃L[ℝ] Q :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hL : MeasurePreserving L volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hL' : MeasurePreserving L.symm (volume.prod volume) volume :=
    MeasurePreserving.symm L.toHomeomorph.toMeasurableEquiv hL
  have he (t θ : ℝ) : L.symm (t,θ) = !₂[t,θ] := by
    apply L.injective
    rw [L.apply_symm_apply]
    rfl
  have he' : L.symm (1,0) = e 0 := by
    apply L.injective
    rw [L.apply_symm_apply]
    change ((1,0) : Q) = ((e 0) 0,(e 0) 1)
    simp
  have hR : IsFiniteMeasure (volume.restrict (B 6)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hg : IntegrableOn (g 0) (B 5) :=
    ((hi 0).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)
  let G := (B 5).indicator (g 0) ∘ L.symm
  have hG : Integrable G (volume.prod volume) :=
    hL'.integrable_comp_of_integrable (hg.integrable_indicator measurableSet_ball)
  obtain ⟨u,hu,hl,hd⟩ := exists_weak_smooth_approximation
    (r := 5) (by norm_num) (by norm_num) hc hi hw
  let v := fun n x => fderiv ℝ (u n) x (e 0)
  let V := fun n => (B 5).indicator (v n) ∘ L.symm
  have hv (n) : IntegrableOn (v n) (B 5) := by
    have hc' : Continuous (v n) :=
      ((hu n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc'.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) 5)).mono_set ball_subset_closedBall
  have hV (n) : Integrable (V n) (volume.prod volume) :=
    hL'.integrable_comp_of_integrable ((hv n).integrable_indicator measurableSet_ball)
  have hlim : Tendsto (fun n => eLpNorm (V n - G) 1 (volume.prod volume)) atTop (𝓝 0) := by
    let μ := volume.restrict (B 5)
    let α : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
    have hα : μ univ ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num [α]) (by
      unfold μ
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top.ne)
    have h := ENNReal.Tendsto.mul_const (hd 0).2 (Or.inr hα)
    rw [zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
    intro n
    have hi' : Integrable ((B 5).indicator (v n - g 0)) :=
      ((hv n).sub hg).integrable_indicator measurableSet_ball
    have heq : V n - G = (B 5).indicator (v n - g 0) ∘ L.symm := by
      ext q
      simp only [V,G,Pi.sub_apply,Function.comp_apply,indicator]
      split <;> simp
    dsimp only
    rw [heq,eLpNorm_comp_measurePreserving hi'.aestronglyMeasurable hL',
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((hv n).sub hg).aestronglyMeasurable
  obtain ⟨j,hj,hj'⟩ := band_moment_slice_subseq (fun n => (hV n).sub hG) hlim
  filter_upwards [hj', hG.prod_left_ae, ae_all_iff.mpr (fun n => (hV n).prod_left_ae)]
    with θ hθ hgθ hvθ hθ' a b ha hab hb y hy
  have hball (t) (ht : t ∈ Icc a b) : L.symm (t,θ) ∈ B 5 := by
    rw [he,mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    have ht' := sq_le_sq₀ (ha.trans ht.1) (by norm_num : (0:ℝ) ≤ 1) |>.mpr (ht.2.trans hb)
    have hθ'' := sq_le_sq.mpr (show |θ| ≤ |(4:ℝ)| by
      rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]
      exact (abs_le.mpr ⟨hθ'.1.le,hθ'.2⟩).trans pi_lt_four.le)
    change t^2 + θ^2 < 5^2
    linarith only [ht',hθ'']
  have hu' (t) (ht : t ∈ Icc a b) :
      Tendsto (fun n => u (j n) (L.symm (t,θ))) atTop (𝓝 (y t)) := by
    rw [← hy t ht, ← he]
    exact (hl.tendsto_at (ball_subset_closedBall (hball t ht))).comp hj.tendsto_atTop
  have hd' (n) (t) (ht : t ∈ Icc a b) :
      HasDerivAt (fun r => u (j n) (L.symm (r,θ))) (V (j n) (t,θ)) t := by
    have h₀ : HasDerivAt (fun r => L.symm (r,θ)) (L.symm (1,0)) t :=
      L.symm.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))
    rw [he'] at h₀
    simp only [V,Function.comp_apply,indicator_of_mem (hball t ht)]
    exact ((hu (j n)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₀
  obtain ⟨hac,hder⟩ := band_moment_slice_limit (G := fun n t => V (j n) (t,θ))
    (u := fun n t => u (j n) (L.symm (t,θ))) hab hgθ (fun n => hvθ (j n)) hu' hd' hθ
  refine ⟨hac,?_⟩
  filter_upwards [hder] with t ht ht'
  have hh := ht ht'
  simp only [G,Function.comp_apply,indicator_of_mem (hball t (mem_Icc_of_Ioo ht'))] at hh
  rw [he] at hh
  exact hh

theorem band_moment_norm_slice {Y Z : ℝ → E3} {a b : ℝ}
    (hab : a ≤ b)
    (hy : ∀ i, AbsolutelyContinuousOnInterval (fun r => Y r i) a b ∧
      ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt (fun r => Y r i) (Z t i) t) :
    AbsolutelyContinuousOnInterval (fun r => ‖Y r‖) a b ∧
    ∀ᵐ t : ℝ, t ∈ Ioo a b → |deriv (fun r => ‖Y r‖) t| ≤ ‖Z t‖ := by
  let c := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (v : E3) : v 0 • c 0 + v 1 • c 1 + v 2 • c 2 = v := by
    simpa only [c, Fin.sum_univ_three, EuclideanSpace.basisFun_repr] using c.sum_repr v
  have he' : (fun r => Y r 0 • c 0) + (fun r => Y r 1 • c 1) + (fun r => Y r 2 • c 2) = Y :=
    funext fun _ => he _
  have h (i) : AbsolutelyContinuousOnInterval (fun r => Y r i • c i) a b :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (c i)).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hy i).1
  have hY : AbsolutelyContinuousOnInterval Y a b := by
    rw [← he']
    exact ((h 0).add (h 1)).add (h 2)
  have hac : AbsolutelyContinuousOnInterval (fun r => ‖Y r‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hY
  refine ⟨hac,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (hy i).2), hac.ae_differentiableAt] with t ht hu ht'
  have hd (i) := (ht i ht').smul_const (c i)
  have hv := ((hd 0).add (hd 1)).add (hd 2)
  rw [he', he] at hv
  have hn := hu (by rw [uIcc_of_le hab]; exact mem_Icc_of_Ioo ht')
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto_of_tendsto' (hasDerivAt_iff_tendsto_slope.mp hn.hasDerivAt).norm
    (hasDerivAt_iff_tendsto_slope.mp hv).norm (fun r => ?_)
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,Real.norm_eq_abs (‖Y r‖ - ‖Y t‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)

/-- The active-ray hypothesis of `band_moment_test_dc` for one selected cell.
Here `z` is a continuous weakly differentiable localization of the polar
pullback of the field. Only its values on the closed active intervals
and a two-dimensional almost everywhere derivative bound enter the trace. -/
theorem band_moment_ac {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {f : E3 → ℝ} {Y : E3 → E3} {D : E3 → ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {z : Plane → E3} {g : Fin 2 → Plane → E3}
    (hc : ∀ j, ContinuousOn (fun x => z x j) (B 6))
    (hi : ∀ j i, MemLp (fun x => g i x j) 4 (volume.restrict (B 6)))
    (hw : ∀ j i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B 6 →
      (∫ x in B 6, g i x j * ψ x) = -(∫ x in B 6, z x j * fderiv ℝ ψ x (e i))) :
    let l := k * cappedRadius S d p / 20
    let X := fun q => (A p q).1
    (∀ θ ∈ Ioc (-π) π, f (X (T p θ,θ)) ≠ 0 →
      ∀ t ∈ Icc l (T p θ), z !₂[t,θ] = Y (X (t,θ))) →
    (∀ᵐ q : Q, q.2 ∈ Ioc (-π) π → f (X (T p q.2,q.2)) ≠ 0 →
      q.1 ∈ Ioo l (T p q.2) → ‖g 0 !₂[q.1,q.2]‖ ≤ D (X q)) →
    ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f (X (T p θ,θ)) ≠ 0 →
      let y := fun t => ‖Y (X (t,θ))‖
      AbsolutelyContinuousOnInterval y l (T p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T p θ) → |deriv y t| ≤ D (X (t,θ)) := by
  intro l X hz hD
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  obtain ⟨_,_,_,_,hstop⟩ := hfan p hp
  rw [Measure.volume_eq_prod] at hD
  have hD' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hD)
  have hslices (j) := band_moment_disk_slice (z := fun x => z x j)
    (g := fun i x => g i x j) (hc j) (hi j) (hw j)
  filter_upwards [ae_all_iff.mpr hslices,hD'] with θ hθ hdθ hθ' hf
  obtain ⟨ht,_⟩ := hstop θ hθ'
  change T p θ ∈ Ico (2*l) (2*d) at ht
  have hl' : l ≤ T p θ := by linarith only [hl,ht.1]
  have hb : T p θ ≤ 1 := by linarith only [hd',ht.2]
  obtain ⟨hac,hder⟩ := band_moment_norm_slice (Y := fun t => Y (X (t,θ)))
    (Z := fun t => g 0 !₂[t,θ]) hl' fun i =>
      hθ i hθ' l (T p θ) hl.le hl' hb (fun t => Y (X (t,θ)) i)
        (fun t h => congrArg (fun w : E3 => w i) (hz θ hθ' hf t h))
  refine ⟨hac,?_⟩
  filter_upwards [hder,hdθ] with t ht ht' h
  exact (ht h).trans (ht' hθ' hf h)

end RemovableSingularityLean.Weights
