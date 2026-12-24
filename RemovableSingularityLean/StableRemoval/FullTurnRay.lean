/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnJacobi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted area along one minimizing ray

§7. Average f² j on the outer half of the core c/Q
and use the lower curvature bound there. For r beyond this core
point, differentiate f² (j + (r-u) j') at u, so the two first
derivatives of the Jacobi field cancel. The backward estimate for
shorter r uses only that j is increasing.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set MeasureTheory LocalGeometry OneSidedCurvature

/-- Cost with a free positive parameter for the mixed gradient term.
The radius d and the gradient are both in the original metric. -/
@[expose] noncomputable def fullTurnRayCost (ε κ d f g : ℝ) : ℝ :=
  κ^2*f^2 + ε*(f/d)^2 + ε⁻¹*g^2

theorem full_turn_cost_nonneg {ε : ℝ} (hε : 0 < ε) (κ d f g : ℝ) :
    0 ≤ fullTurnRayCost ε κ d f g := by
  unfold fullTurnRayCost
  positivity

private theorem full_turn_cost_mixed {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (κ f g : ℝ) :
    |2*f*g| ≤ d * fullTurnRayCost ε κ d f g := by
  have hh : 2*|f/d| * |g| ≤ ε*(f/d)^2 + ε⁻¹*g^2 := by
    have hu := sq_nonneg (ε*|f/d| - |g|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hu
    apply le_of_mul_le_mul_left _ hε
    rw [mul_add,mul_inv_cancel_left₀ hε.ne']
    linarith only [hu]
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  calc
    _ = d * (2*|f/d| * |g|) := by rw [abs_div,abs_of_pos hd]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.trans
      (by unfold fullTurnRayCost; linarith only [mul_nonneg (sq_nonneg κ) (sq_nonneg f)])) hd.le

private theorem full_turn_increase {a b R L : ℝ} {F G E : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R) (hL : 0 ≤ L)
    (hd : ∀ t ∈ Icc a b, HasDerivAt F (G t) t) (hG : ContinuousOn G (Icc a b))
    (hE : ContinuousOn E (Icc 0 R)) (hE₀ : ∀ t ∈ Icc 0 R, 0 ≤ E t)
    (he : ∀ t ∈ Icc a b, G t ≤ L * E t) :
    F b - F a ≤ L * ∫ t in Ioc 0 R, E t := by
  have hi : IntegrableOn E (Ioc 0 R) :=
    hE.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub : Ioc a b ⊆ Ioc 0 R := Ioc_subset_Ioc ha hb
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (hG.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le hab] at h
  rw [← h,← integral_const_mul]
  have hi' := hi.const_mul L
  refine (setIntegral_mono_on (hG.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (IntegrableOn.mono_set hi' hsub) measurableSet_Ioc
    (fun _ ht => he _ (Ioc_subset_Icc_self ht))).trans ?_
  refine setIntegral_mono_set hi' ?_ (Filter.Eventually.of_forall fun _ h => hsub h)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg hL (hE₀ t (Ioc_subset_Icc_self ht))

private theorem full_turn_ray_core {c Q R : ℝ} {W E : ℝ → ℝ}
    (hc : 0 < c) (hq : 0 < Q) (hR : c/Q ≤ R)
    (hw : ContinuousOn W (Icc 0 R)) (he : ContinuousOn E (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ E t)
    (hb : ∀ t ∈ Icc (c/Q/2) (c/Q), Q^2 * W t ≤ 4 * E t) :
    ∃ s ∈ Icc (c/Q/2) (c/Q), c*Q*W s ≤ 8 * ∫ t in Ioc 0 R, E t := by
  have hq' := div_pos hc hq
  have h := half_le_self hq'.le
  have hu := (half_pos hq').le
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
    (hw.mono (Icc_subset_Icc hu hR))
  refine ⟨s,hs,?_⟩
  have hi : IntegrableOn (fun t => 4 * E t) (Ioc 0 R) :=
    (he.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul 4
  have hsub := Ioc_subset_Ioc hu hR
  have hi' : IntegrableOn (fun _ => Q^2*W s) (Ioc (c/Q/2) (c/Q)) := integrable_const _
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun t => 4*E t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by norm_num) (hn t (Ioc_subset_Icc_self ht))
  have hi'' := setIntegral_mono_set hi hn' (Filter.Eventually.of_forall fun _ h => hsub h)
  have he' := (setIntegral_mono_on hi' (hi.mono_set hsub) measurableSet_Ioc
    (fun t ht => (mul_le_mul_of_nonneg_left (hmin (Ioc_subset_Icc_self ht)) (sq_nonneg Q)).trans
      (hb t (Ioc_subset_Icc_self ht)))).trans hi''
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h,smul_eq_mul,integral_const_mul,
    show (c/Q-c/Q/2)*(Q^2*W s) = c*Q*W s/2 by field_simp; ring] at he'
  linarith only [he']

private theorem full_turn_ray_forward {ε d c T j m K κ f g r u : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hd : 0 < d) (hd' : d ≤ 2*T)
    (hj : 0 ≤ j) (hm : 0 ≤ m) (hm' : d*m ≤ 8/c*j) (hk : |K| ≤ κ^2)
    (hs : 0 ≤ r-u) (hs' : r-u ≤ T) :
    2*f*g * (j + (r-u)*m) + f^2*((r-u)*(-K*j)) ≤
      ((3+8/c)*T) * (fullTurnRayCost ε κ d f g * j) := by
  let e := fullTurnRayCost ε κ d f g
  have he := full_turn_cost_nonneg hε κ d f g
  have he' := mul_nonneg he hj
  have hu := full_turn_cost_mixed hε hd κ f g
  have h₁ : 2*f*g * j ≤ 2*T*(e*j) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (hu.trans (mul_le_mul_of_nonneg_right hd' he))) hj
  have h₂ : 2*f*g * m ≤ 8/c*(e*j) := by
    calc
      _ ≤ d*e*m := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu) hm
      _ = e * (d*m) := by ring
      _ ≤ e * (8/c*j) := mul_le_mul_of_nonneg_left hm' he
      _ = _ := by ring
  have h₃ : f^2*(-K*j) ≤ e*j := by
    rw [← mul_assoc]
    have hke : -K ≤ κ^2 := (neg_le_abs _).trans hk
    refine mul_le_mul_of_nonneg_right ?_ hj
    unfold e fullTurnRayCost
    linarith only [mul_le_mul_of_nonneg_left hke (sq_nonneg f),
      mul_nonneg hε.le (sq_nonneg (f/d)),mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg g)]
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hs
  have h₅ := mul_le_mul_of_nonneg_right hs'
    (show 0 ≤ 8/c*(e*j)+e*j from add_nonneg (mul_nonneg (by positivity) he') he')
  change _ ≤ ((3+8/c)*T) * (e*j)
  linarith only [h₁,h₄,h₅]

private theorem full_turn_ray_backward {ε d T j m κ f g : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hd' : d ≤ 2*T) (hj : 0 ≤ j) (hm : 0 ≤ m) :
    -(2*f*g*j + f^2*m) ≤ 2*T*(fullTurnRayCost ε κ d f g * j) := by
  have he := full_turn_cost_nonneg hε κ d f g
  have hu := (neg_le_abs _).trans ((full_turn_cost_mixed hε hd κ f g).trans
    (mul_le_mul_of_nonneg_right hd' he))
  linarith only [mul_le_mul_of_nonneg_right hu hj,mul_nonneg (sq_nonneg f) hm]

private theorem full_turn_core_scalar {c Q T s w J j m : ℝ}
    (hc : 0 < c) (hq : 0 < Q) (hqt : 1 ≤ Q*T) (hs : c/Q/2 ≤ s)
    (hj : 0 ≤ j) (hm : 0 ≤ m) (hm' : s*m ≤ 2*j) (h : c*Q*(w^2*j) ≤ 8*J) :
    w^2*j ≤ 8/c*T*J ∧ w^2*m ≤ 32/c^2*J := by
  constructor
  · have hh : w^2*j ≤ T*(Q*(w^2*j)) := by
      linarith only [mul_le_mul_of_nonneg_right hqt (mul_nonneg (sq_nonneg w) hj)]
    have ht : 0 ≤ T := (pos_of_mul_pos_right (zero_lt_one.trans_le hqt) hq.le).le
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_left hh hc.le]
  have h₁ : c*m ≤ 4*Q*j := by
    have hu : c ≤ 2*s*Q := (div_le_iff₀ hq).mp (by linarith only [hs])
    linarith only [mul_le_mul_of_nonneg_right hu hm, mul_le_mul_of_nonneg_left hm' hq.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc.le (sq_nonneg w))]

private theorem full_turn_ray_position {f g j m E K : ℝ → ℝ} {T R r s L : ℝ}
    (hs : s ∈ Icc 0 R) (hr : r ∈ Icc 0 R) (hT : 0 < T) (hL : 2 ≤ L)
    (hE : ContinuousOn E (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ E t)
    (hj : ∀ t ∈ Icc 0 R, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc 0 R, HasDerivAt m (-K t * j t) t)
    (hf : ∀ t ∈ Icc 0 R, HasDerivAt f (g t) t)
    (hg : ContinuousOn g (Icc 0 R)) (hk : ContinuousOn K (Icc 0 R))
    (hfwd : ∀ t ∈ Icc s r, 2*f t*g t * (j t + (r-t)*m t) +
      f t^2*((r-t)*(-K t*j t)) ≤ L*T*E t)
    (hback : ∀ t ∈ Icc r s, -(2*f t*g t*j t + f t^2*m t) ≤ 2*T*E t)
    (hm₀ : 0 ≤ m s) (hR : R ≤ T) :
    f r^2*j r ≤ f s^2*j s + T*(f s^2*m s) + L*T*∫ t in Ioc 0 R, E t := by
  have hcj : ContinuousOn j (Icc 0 R) := fun t h => (hj t h).continuousAt.continuousWithinAt
  have hcm : ContinuousOn m (Icc 0 R) := fun t h => (hm t h).continuousAt.continuousWithinAt
  have hcf : ContinuousOn f (Icc 0 R) := fun t h => (hf t h).continuousAt.continuousWithinAt
  have hw (t) (ht : t ∈ Icc 0 R) : HasDerivAt (fun v => f v^2) (2*f t*g t) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using (hf t ht).fun_pow 2
  have hsm := mul_nonneg (sq_nonneg (f s)) hm₀
  rcases le_total s r with h|h
  · let V := fun t => f t^2 * (j t + (r-t)*m t)
    have hd (t) (ht : t ∈ Icc s r) : HasDerivAt V
        (2*f t*g t*(j t + (r-t)*m t) + f t^2*((r-t)*(-K t*j t))) t := by
      have ht' := Icc_subset_Icc hs.1 hr.2 ht
      refine ((hw t ht').mul ((hj t ht').add
        (((hasDerivAt_id' t).const_sub r).mul (hm t ht')))).congr_deriv ?_
      simp only [Pi.add_apply,Pi.mul_apply]
      ring
    have h' := full_turn_increase hs.1 h hr.2 (mul_nonneg (zero_le_two.trans hL) hT.le)
      hd (((((continuousOn_const.mul hcf).mul hg).mul
        (hcj.add ((continuousOn_const.sub continuousOn_id).mul hcm))).add
        ((hcf.pow 2).mul ((continuousOn_const.sub continuousOn_id).mul
          (hk.neg.mul hcj)))).mono (Icc_subset_Icc hs.1 hr.2)) hE hn hfwd
    simp only [V,sub_self,zero_mul,add_zero] at h'
    have hst : r-s ≤ T := (sub_le_self r hs.1).trans (hr.2.trans hR)
    linarith only [h',mul_le_mul_of_nonneg_right hst hsm]
  let V := fun t => -(f t^2*j t)
  have hd (t) (ht : t ∈ Icc r s) : HasDerivAt V
      (-(2*f t*g t*j t + f t^2*m t)) t := by
    have ht' := Icc_subset_Icc hr.1 hs.2 ht
    exact ((hw t ht').mul (hj t ht')).neg
  have h' := full_turn_increase hr.1 h hs.2 (mul_nonneg zero_le_two hT.le) hd
    (((((continuousOn_const.mul hcf).mul hg).mul hcj).add
      ((hcf.pow 2).mul hcm)).neg.mono (Icc_subset_Icc hr.1 hs.2)) hE hn hback
  have hi : 0 ≤ ∫ t in Ioc 0 R, E t :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => hn t (Ioc_subset_Icc_self ht)
  unfold V at h'
  linarith only [h',mul_nonneg hT.le hsm,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hT.le) hi]

/-- The factor in the pointwise ray estimate depends only on the core fraction. -/
@[expose] noncomputable def fullTurnRayFactor (c : ℝ) : ℝ :=
  8/c + 32/c^2 + (3+8/c)

theorem full_turn_ray {j m f g κ K d : ℝ → ℝ} {T R Q H c ε : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/8) (hε : 0 < ε) (hT : 0 < T)
    (hj0 : j 0 = 0) (hm0 : m 0 = 1)
    (hj : ∀ t ∈ Icc 0 R, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc 0 R, HasDerivAt m (-K t * j t) t)
    (hk : ContinuousOn K (Icc 0 R)) (hκ : ContinuousOn κ (Icc 0 R))
    (hH : 0 ≤ H) (hK : ∀ t ∈ Icc 0 R, K t ≤ H)
    (hgauss : ∀ t ∈ Icc 0 R, |K t| ≤ κ t ^ 2)
    (hshort : H*R^2 ≤ 1/8) (hR : R ≤ T) (hq : 0 < Q) (hqt : 1 ≤ Q*T) (hcR : c/Q ≤ R)
    (hbase : ∀ t ∈ Icc 0 (c/Q), Q/2 ≤ κ t ∧ κ t ≤ 2*Q)
    (hdc : ContinuousOn d (Icc 0 R))
    (hd : ∀ t ∈ Icc 0 R, 0 < d t ∧ 0 ≤ κ t ∧ κ t * d t ≤ 1)
    (hlip : ∀ t ∈ Icc 0 R, ∀ v ∈ Icc 0 t, d t ≤ t-v + d v)
    (hinit : d 0 ≤ 1/Q)
    (hg : ContinuousOn g (Icc 0 R)) (hf : ∀ t ∈ Icc 0 R, HasDerivAt f (g t) t)
    (r : ℝ) (hr : r ∈ Ioc 0 R) :
    f r^2 * j r ≤ fullTurnRayFactor c * T *
      ∫ t in Ioc 0 R, fullTurnRayCost ε (κ t) (d t) (f t) (g t) * j t := by
  let W := fun t => f t^2*j t
  let E := fun t => fullTurnRayCost ε (κ t) (d t) (f t) (g t)*j t
  have hj₀ (t) (ht : t ∈ Icc 0 R) : 0 ≤ j t := (div_nonneg ht.1 zero_le_two).trans
    (mass_jacobi_lower hj0 hm0 hj hm hH hK hshort t ht)
  have hm₀ (t) (ht : t ∈ Icc 0 R) : 0 ≤ m t := (polar_jacobi_deriv_pos
    hj0 hm0 hj hm hH hK ht ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hH).trans_lt
      (hshort.trans_lt (by norm_num)))).le
  have hcj : ContinuousOn j (Icc 0 R) := fun t h => (hj t h).continuousAt.continuousWithinAt
  have hcf : ContinuousOn f (Icc 0 R) := fun t h => (hf t h).continuousAt.continuousWithinAt
  have hw : ContinuousOn W (Icc 0 R) := (hcf.pow 2).mul hcj
  have he : ContinuousOn E (Icc 0 R) :=
    ((((hκ.pow 2).mul (hcf.pow 2)).add
      (continuousOn_const.mul ((hcf.div hdc (fun t ht => (hd t ht).1.ne')).pow 2))).add
      (continuousOn_const.mul (hg.pow 2))).mul hcj
  have hn (t) (ht : t ∈ Icc 0 R) : 0 ≤ E t :=
    mul_nonneg (full_turn_cost_nonneg hε _ _ _ _) (hj₀ t ht)
  have hsub : Icc (c/Q/2) (c/Q) ⊆ Icc 0 R :=
    Icc_subset_Icc (half_pos (div_pos hc hq)).le hcR
  have hb (t) (ht : t ∈ Icc (c/Q/2) (c/Q)) : Q^2 * W t ≤ 4 * E t := by
    have hu := hbase t ⟨(hsub ht).1,ht.2⟩
    have h₁ : Q^2 ≤ 4*(κ t)^2 := by
      linarith only [pow_le_pow_left₀ (half_pos hq).le hu.1 2]
    have h₂ : Q^2*f t^2 ≤ 4*fullTurnRayCost ε (κ t) (d t) (f t) (g t) := by
      unfold fullTurnRayCost
      linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f t)),
        mul_nonneg hε.le (sq_nonneg (f t/d t)),mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg (g t))]
    unfold W E
    rw [← mul_assoc,← mul_assoc 4]
    exact mul_le_mul_of_nonneg_right h₂ (hj₀ t (hsub ht))
  obtain ⟨s,hs,hmin⟩ := full_turn_ray_core hc hq hcR hw he hn hb
  have hs' := hsub hs
  have hcore := full_turn_core_jacobi hc hc' hq hj hm hj₀ hm₀ hgauss hbase hs hs'.2
  obtain ⟨h₁,h₂⟩ := full_turn_core_scalar (w := f s) hc hq hqt hs.1 (hj₀ s hs')
    (hm₀ s hs') hcore hmin
  have hdT (t) (ht : t ∈ Icc 0 R) : d t ≤ 2*T := by
    have ht' := hlip t ht 0 (left_mem_Icc.mpr ht.1)
    linarith only [ht',hinit,(div_le_iff₀ hq).mpr (show 1 ≤ T*Q from by rwa [mul_comm]),ht.2,hR]
  have h := full_turn_ray_position (L := 3+8/c) hs' (Ioc_subset_Icc_self hr) hT
    (by linarith only [show 0 < 8/c by positivity]) he hn hj hm hf hg hk
    (fun t ht => by
      have ht' : t ∈ Icc 0 R := ⟨hs'.1.trans ht.1,ht.2.trans hr.2⟩
      exact full_turn_ray_forward hc hε (hd t ht').1 (hdT t ht') (hj₀ t ht') (hm₀ t ht')
        (full_turn_outer_jacobi hc hc' hq hj hm hj₀ hm₀ hgauss hd hlip hinit
          (hs.1.trans ht.1) ht'.2) (hgauss t ht') (sub_nonneg.mpr ht.2)
          ((sub_le_self r ht'.1).trans (hr.2.trans hR)))
    (fun t ht => by
      have ht' : t ∈ Icc 0 R := ⟨hr.1.le.trans ht.1,ht.2.trans hs'.2⟩
      exact full_turn_ray_backward hε (hd t ht').1 (hdT t ht') (hj₀ t ht') (hm₀ t ht'))
    (hm₀ s hs') hR
  change _ ≤ fullTurnRayFactor c * T * ∫ t in Ioc 0 R, E t
  unfold fullTurnRayFactor
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ hT.le]

end RemovableSingularityLean.StableRemoval
