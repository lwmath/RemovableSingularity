/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArea
import RemovableSingularityLean.Weights.BandMomentCutoff
public import RemovableSingularityLean.Weights.BandMomentStability
public import RemovableSingularityLean.Weights.BandStepCosts
public import RemovableSingularityLean.Weights.BandIterate
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Weights.InitialGradient
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Window costs from the preceding count

§6 and §7. Use the end and
transition estimates of the same count that produced the normalized
weight. The constants for the first test are independent of its
terminal exponent, the number of annuli and the transition width.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric InnerProductSpace MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped ContDiff RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {δ : ℕ → ℝ} {M α ε J c η H τ C₁ : ℝ} {i : ℕ}
    {k φ : ℝ → ℝ}

private theorem band_moment_transition (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hη' : η ≤ 1) (hτ : 3*τ ≤ 1/2)
    (hδ : 0 ≤ δ (i+1+1)*M) {B : ℝ} (hB : 0 ≤ B) :
    let W := bandIterate S α ε M δ k J c
    let j := i+1
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let ψ := bandPsi φ η (bandCutoff (δ (j+1)*M)/1000)
    let E := {x ∈ U | M/4 ≤ |logRadius x - M|}
    let R := {x ∈ U | d x ≤ H*bandCutoff (δ j*M)}
    let G := fun x => B*(E.indicator (fun _ => 1) x + R.indicator (fun y => d y ^ (-2:ℝ)) x)
    let Y := fun x => G x * W j x * ψ (d x)
    bandStepCosts S M δ i (initialWeight S α ε M) (W i) k α J c φ η C₁ H τ →
    IntegrableOn (W j) U radialMeasure →
      (∀ x ∈ countDomain S M δ j, 0 < W j x) ∧ IntegrableOn Y U radialMeasure ∧
      (∫ x in U, Y x ∂radialMeasure) ≤ B := by
  intro W j U d ψ E R G Y hstep hi
  obtain ⟨_,_,_,hw,_,_,hend,hrim⟩ := hstep
  have hw' (x) (hx : x ∈ countDomain S M δ j) : 0 < W j x := (hw x hx).1
  have hu : MeasurableSet U := count_core_measurable hs hp M δ j
  have hsub := count_core_subset S M δ j
  have he : MeasurableSet E := hu.inter (measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((show Measurable logRadius from
      measurable_norm.log.neg).sub_const M)))
  have he' : E ⊆ U := fun _ h => h.1
  have hr' : R ⊆ U := fun _ h => h.1
  have hm : MeasurableSet R := by
    let z := H*bandCutoff (δ j*M)
    have h : R = U ∩ ((↑) : S → E3) '' {x : S | d x ≤ z} := by
      ext x
      exact ⟨fun hx => ⟨hx.1,⟨x,hx.1.1.1⟩,hx.2,rfl⟩,by
        rintro ⟨hx,y,hy,rfl⟩
        exact ⟨hx,hy⟩⟩
    have hd : Measurable (fun x : S => d x) :=
      (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
    exact h.symm ▸ hu.inter ((measurableSet_gap_surface hs).subtype_image
      (measurableSet_le hd (measurable_const (a := z))))
  obtain ⟨he₀,he₁⟩ := hend E he (he'.trans hsub) (fun _ h => h.2)
  obtain ⟨_,_,hr₀,hr₁⟩ := hrim R hm (hr'.trans hsub) (fun _ h => h.2)
  let F := fun x => W j x * ψ (d x)
  let T := bandMomentDensity S (W j) φ η M δ j
  let V := fun x => W j x * d x ^ (-4:ℝ)
  change IntegrableOn T R radialMeasure at hr₀
  change (∫ x in R, T x ∂radialMeasure) < τ at hr₁
  change IntegrableOn V E radialMeasure at he₀
  change (∫ x in E, V x ∂radialMeasure) < τ at he₁
  have hd (x) (hx : x ∈ U) : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left
    (Nat.succ_ne_zero i))
  have hfv (x) (hx : x ∈ E) : 0 ≤ F x ∧ F x ≤ V x := by
    have hn : 0 < ‖x‖ := hx.1.1.2.1
    have hd' : d x ≤ 1 := (div_le_iff₀ hn).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [hn]))
    have ht : 0 < bandCutoff (δ (j+1)*M)/1000 := div_pos (exp_pos _) (by norm_num)
    have ht' : bandCutoff (δ (j+1)*M)/1000 ≤ 1 := by
      have h : bandCutoff (δ (j+1)*M) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ)
      linarith only [h]
    have h := (hw' x (hsub hx.1)).le
    refine ⟨mul_nonneg h (exp_pos _).le,mul_le_mul_of_nonneg_left ?_ h⟩
    exact (band_psi_bounds hc hmon hl hr hη ht (hd x hx.1) hd' ht').2.trans
      (rpow_le_rpow_of_exponent_ge (hd x hx.1) hd' (by linarith only [hη']))
  have hf : IntegrableOn F E radialMeasure := by
    have hψ : ContinuousOn (fun x => ψ (d x)) E :=
      (band_psi_smooth hc η _).continuousOn.comp
        ((initial_radius_continuous hs hp).mono (fun _ h => h.1.1.1)) (fun x h => hd x h.1)
    refine he₀.mono' (((hi.mono_set he').aemeasurable.mul
      (hψ.aemeasurable he)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem he] with x hx
    rw [Real.norm_of_nonneg (hfv x hx).1]
    exact (hfv x hx).2
  have hf' : (∫ x in E, F x ∂radialMeasure) ≤ τ :=
    (setIntegral_mono_on hf he₀ he (fun x hx => (hfv x hx).2)).trans he₁.le
  have ha : IntegrableOn (E.indicator F) U radialMeasure :=
    ((integrable_indicator_iff he).mpr hf).integrableOn
  have hb : IntegrableOn (R.indicator T) U radialMeasure :=
    ((integrable_indicator_iff hm).mpr hr₀).integrableOn
  have hy : Y = fun x => B * (E.indicator F x + R.indicator T x) := by
    funext x
    have ht (x) : T x = W j x * d x ^ (-2:ℝ) * ψ (d x) := rfl
    by_cases h : x ∈ E <;> by_cases h' : x ∈ R <;>
      simp only [Y,G,indicator,h,h',ite_true,ite_false,F,ht] <;> ring
  rw [hy]
  refine ⟨hw',(ha.add hb).const_mul _,?_⟩
  rw [integral_const_mul,integral_add ha hb,setIntegral_indicator he,setIntegral_indicator hm,
    inter_eq_self_of_subset_right he',inter_eq_self_of_subset_right hr']
  exact mul_le_of_le_one_right hB (by linarith only [hf',hr₁,hτ])

/-- Change from the window norms into the common weighted norm at
the initial field and back at the current field. The initial gradient
comes from the original profile. All levels in the common norm are
tested against the current weight. -/
theorem band_moment_count_costs {I : E3 → E3 → ℝ} {K A B v : ℝ} {χ : E3 → ℝ}
    {F : Finset ℕ} {u e s : ℕ → E3 → ℝ} {R : ℕ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hη' : η ≤ 1) (hτ : 3*τ ≤ 1/2)
    (hδ : 0 ≤ δ (i+1+1)*M) (hA : 0 < A) (hB : 0 ≤ B) (hv : 0 < v) (hK : 0 ≤ K)
    (hmass : 0 < initialMass S α ε M) (hε : ε ∈ Icc (0:ℝ) 1) :
    let W := bandIterate S α ε M δ k J c
    let j := i+1
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let t := bandCutoff (δ (j+1)*M)/1000
    let ψ := bandPsi φ η t
    let E := {x ∈ U | M/4 ≤ |logRadius x - M|}
    let R₀ := {x ∈ U | d x ≤ H*bandCutoff (δ j*M)}
    let Z := fun l => bandZ S (W l) (bandExponent α c l)
    let P := fun l x => ⟪fluxIntrinsicTensor I S x (Z l x),Z l x⟫
    let V := fun l x => χ x^2*W j x*ψ (d x)*P l x
    let r := fun l => √(∫ x in U, V l x ∂radialMeasure)
    let g := fun n => bandAnnularMomentDensity (W j) (u n) (s n) φ η t (R n)
    let C := fun n x => (u n x^2 + e n x^2)*W j x*ψ (s n x)
    let Y := fun n x => u n x^2*W j x*ψ (s n x)*P j x
    let L := exp (η*A)
    let D := L*(1+B)
    let r₀ := √(v*η^2/(D*(A^2*L)))
    let m := ∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure
    let Cc := ∑ n ∈ F, ∫ x in U, C n x ∂radialMeasure
    bandStepCosts S M δ i (initialWeight S α ε M) (W i) k α J c φ η C₁ H τ →
    IntegrableOn (W j) U radialMeasure → (∫ x in U, W j x ∂radialMeasure) = 1 →
    (∀ x ∈ U, ‖joP I (x,gapBaseNormal S x x)‖ ≤ K ∧
      ∀ w, ⟪gapBaseNormal S x x,w⟫ = 0 → 0 ≤ joP I (x,gapBaseNormal S x x) w w) →
    ContinuousOn χ U → (∀ x ∈ U, χ x^2 ≤ 1) → (∀ x ∈ countInterior S M δ j, χ x = 1) →
    (∀ x ∈ U, χ x^2 = ∑ n ∈ F, u n x^2) →
    (∀ᵐ x ∂radialMeasure.restrict U, (∑ n ∈ F, e n x^2) ≤ B*χ x^2 +
      B*(E.indicator (fun _ => 1) x + R₀.indicator (fun y => d y ^ (-2:ℝ)) x)) →
    (∀ x ∈ U, ∀ n ∈ F, u n x ≠ 0 ∨ e n x ≠ 0 →
      0 < s n x ∧ s n x ≤ A*(‖x‖/R n)*d x ∧ |log (d x) - log (s n x)| ≤ A) →
    IntegrableOn (V 0) U radialMeasure → IntegrableOn (V j) U radialMeasure →
    (∀ n ∈ F, IntegrableOn (g n) U radialMeasure ∧
      IntegrableOn (C n) U radialMeasure ∧ IntegrableOn (Y n) U radialMeasure) →
      (∀ n ∈ F, 0 ≤ ∫ x in U, g n x ∂radialMeasure) ∧
      0 ≤ Cc ∧ Cc ≤ v*η^2*m + (D * r₀^(-η) + L*B) ∧
      r 0 ≤ exp (A*η) * √(K*Cc) ∧
      (∑ n ∈ F, ∫ x in U, Y n x ∂radialMeasure) ≤ (exp (A*η) * r j)^2 := by
  intro W j U d t ψ E R₀ Z P V r g C Y L D r₀ m Cc hstep hi ht hjet hχ hχ' hone hpart
    he hscale h₀ hj hint
  obtain ⟨hw,hG,hG'⟩ := band_moment_transition hs hp hc hmon hl hr hη hη' hτ hδ hB hstep hi
  have hm := count_core_measurable hs hp M δ j
  have hw' (x) (hx : x ∈ U) : 0 < W j x := hw x (count_core_subset S M δ j hx)
  have hP (x) (hx : x ∈ U) : 0 ≤ P j x := by
    have hn := norm_gapBaseNormal hs hx.1.1
    have hg (f) : ⟪gapBaseNormal S x x,gapBaseGradient S f x⟫ = 0 := by
      unfold gapBaseGradient
      rw [NormedSpace.normalize_eq_self_of_norm_eq_one hn]
      exact tube_proj_tangent hn _
    unfold P
    rw [fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
    apply (hjet x hx).2
    simp only [Z,bandZ,bandR,real_inner_smul_right,inner_sub_right,hg,mul_zero,sub_zero]
  have hP₀ (x) (hx : x ∈ U) : P 0 x ≤ K := by
    have hn : ‖Z 0 x‖ ≤ 1 := by
      simp only [Z,W,bandIterate,bandExponent,pow_zero,mul_one]
      exact (initial_gradient hs hx.1.1 (norm_pos_iff.mp hx.1.2.1) hε.1 hmass).trans hε.2
    let p := joP I (x,gapBaseNormal S x x)
    have h₁ : ‖p (Z 0 x)‖ ≤ K := (p.le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (hjet x hx).1)
    unfold P
    rw [fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact ((p (Z 0 x)).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hn).trans h₁))
  have hg (n) (hn : n ∈ F) := (hint n hn).1
  have hC (n) (hn : n ∈ F) := (hint n hn).2.1
  have hY (n) (hn : n ∈ F) := (hint n hn).2.2
  have hT := (band_moment_cutoff hs hp hc hmon hl hr hη (Nat.succ_pos i) hδ hw hi
    hχ hχ' hone).1
  obtain ⟨hc₀,hy⟩ := band_moment_radial_sum (I := I) (θ := bandExponent α c j)
    (R := R) (s := s) (e := e) hc hmon hl hr hη hA hB hv (Nat.succ_pos i) hδ hm hw' hχ'
    hpart he hscale hP hi ht hj hT hG hG' hg hC hY
  have hL : 1 ≤ L := one_le_exp_iff.mpr (mul_nonneg hη.le hA.le)
  have hL' := zero_lt_one.trans_le hL
  have hCc : 0 ≤ Cc := by
    refine Finset.sum_nonneg fun n _ => setIntegral_nonneg hm ?_
    intro x hx
    exact mul_nonneg (mul_nonneg (by positivity) (hw' x hx).le) (exp_pos _).le
  refine ⟨?_,hCc,hc₀,?_,?_⟩
  · intro n hn
    refine setIntegral_nonneg hm ?_
    intro x hx
    by_cases h : u n x = 0
    · simp [g,bandAnnularMomentDensity,h]
    have hn' := (hscale x hx n hn (Or.inl h)).1
    have hw₀ := hw' x hx
    unfold g bandAnnularMomentDensity
    exact mul_nonneg (by positivity) (exp_pos _).le
  · have hpt (x) (hx : x ∈ U) : V 0 x ≤ K * L * (∑ n ∈ F, C n x) := by
      have hw₀ := hw' x hx
      have hψ : 0 < ψ (d x) := exp_pos _
      refine (mul_le_mul_of_nonneg_left (hP₀ x hx)
        (by positivity : 0 ≤ χ x^2*W j x*ψ (d x))).trans ?_
      rw [mul_comm _ K,mul_assoc K]
      apply mul_le_mul_of_nonneg_left _ hK
      rw [hpart x hx,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro n hn
      unfold C
      by_cases h : u n x = 0
      · simp only [h,zero_pow (by decide : 2 ≠ 0),zero_mul]
        exact mul_nonneg hL'.le (mul_nonneg (mul_nonneg (by positivity) hw₀.le) (exp_pos _).le)
      obtain ⟨hs₀,_,hlog⟩ := hscale x hx n hn (Or.inl h)
      have hd : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left (Nat.succ_ne_zero i))
      have h' : ψ (d x) ≤ L*ψ (s n x) := band_psi_log_ratio hc hmon hl hr hη hd hs₀ hlog t
      have hu := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (a := u n x^2) (sq_nonneg (e n x))) hw₀.le
      exact (mul_le_mul hu h' hψ.le (by positivity)).trans_eq (by ring)
    have hbound := setIntegral_mono_on h₀
      ((integrable_finsetSum F hC).const_mul (K*L)) hm hpt
    rw [integral_const_mul,integral_finsetSum F hC] at hbound
    rw [mul_comm A η]
    change √(∫ x in U, V 0 x ∂radialMeasure) ≤ L * √(K*Cc)
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,hbound.trans ?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    change K*L*Cc ≤ L^2*(K*Cc)
    rw [show K*L*Cc = L*(K*Cc) by ring]
    exact mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left hL'.le hL) (by positivity)
  have hpos : 0 ≤ ∫ x in U, V j x ∂radialMeasure := by
    refine setIntegral_nonneg hm ?_
    intro x hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw' x hx).le)
      (exp_pos _).le) (hP x hx)
  unfold r
  rw [mul_comm A η,mul_pow,sq_sqrt hpos]
  exact hy.trans (mul_le_mul_of_nonneg_right (by change L ≤ L^2; rw [sq]; exact le_mul_of_one_le_left hL'.le hL) hpos)

end RemovableSingularityLean.Weights
