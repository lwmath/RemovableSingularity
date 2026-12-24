/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnTransport
public import RemovableSingularityLean.StableRemoval.FullTurnGamma
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the angular derivative

§7. Compare the transported integral to the integral
with the initial weight and initial covector. Only the bad part
requires a free Young parameter. The time integral of the remaining
normal velocity is the signed increment of the normal.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ

variable {S k G : Set E3} {Φ : ℝ → E3 → E3} {N V : E3 → E3}
    {f K Δ : E3 → ℝ} {β : E3 → Cov} {T l ε D E B m τ : ℝ}

private theorem full_turn_shift_point {u v d c : ℝ} {A A' : Cov} {W : E3}
    (hB : 0 ≤ B) (hA : ‖A'‖ ≤ B) (hD : ‖A' - A‖ ≤ B*d) (hW : ‖W‖ ≤ c) :
    |v^2 * A' W - u^2 * A W| ≤
      B * (v^2 * c^2 + u^2 * c^2 + (v-u)^2 + u^2*d^2) := by
  have hd := (norm_nonneg _).trans hD
  have h₁ : |A' W| ≤ B*c :=
    (A'.le_of_opNorm_le hA W).trans (mul_le_mul_of_nonneg_left hW hB)
  have h₂ : |(A'-A) W| ≤ B*d*c :=
    ((A'-A).le_of_opNorm_le hD W).trans (mul_le_mul_of_nonneg_left hW hd)
  have he : v^2*A' W-u^2*A W = (v-u)*(v+u)*A' W + u^2*(A'-A) W := by
    rw [sub_apply]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg u)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg u))).trans ?_
  have hsq := sq_nonneg (2*|v-u| - |v+u| * c)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hsq
  have hsq' := sq_nonneg (u*d-u*c)
  linarith only [mul_nonneg hB hsq,mul_nonneg hB hsq',
    mul_nonneg hB (sq_nonneg ((v-u)*c)),mul_nonneg hB (sq_nonneg (v-u)),
    mul_nonneg hB (sq_nonneg (u*d)),mul_nonneg hB (sq_nonneg (v*c))]

private theorem full_turn_bad_point {u c : ℝ} {A : Cov} {W : E3}
    (hB : 0 ≤ B) (hA : ‖A‖ ≤ B) (hW : ‖W‖ ≤ c) (hτ : 0 < τ) :
    |u^2 * A W| ≤ B * (τ⁻¹ * (u^2*c^2) + τ*u^2) := by
  have h : |A W| ≤ B*c :=
    (A.le_of_opNorm_le hA W).trans (mul_le_mul_of_nonneg_left hW hB)
  rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg u)).trans ?_
  have he : c ≤ τ⁻¹*c^2 + τ := by
    rw [← div_eq_inv_mul,← sub_le_iff_le_add,le_div_iff₀ hτ]
    linarith only [sq_nonneg (c-τ),sq_nonneg c,sq_nonneg τ]
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hB (sq_nonneg u))]

/-- Comparison at a fixed time. The curvature and test increments are
all evaluated against the fixed initial radial area. -/
private theorem full_turn_shift_at [IsFiniteMeasure ((μ).restrict k)] {φ : E3 → E3}
    {a : E3 → Cov} {L : ℝ}
    (hk : IsCompact k) (hG : MeasurableSet G) (hg : G ⊆ k)
    (hf : ContinuousOn f k) (hK : ContinuousOn K k) (hV : ContinuousOn V k)
    (ha : ContinuousOn a k) (hΔ : ContinuousOn Δ k)
    (hφ : Continuous φ) (hm : MapsTo φ k k)
    (hp : MeasurePreserving φ ((μ).restrict k) ((μ).restrict k))
    (hB : 0 ≤ B) (hτ : 0 < τ)
    (hb : ∀ x ∈ k, ‖a x‖ ≤ B) (hv : ∀ x ∈ k, ‖V x‖ ≤ K x)
    (hl : ∀ x ∈ G, ‖a (φ x) - a x‖ ≤ B * Δ x)
    (he : (∫ x in k, f x^2 * K x^2 ∂μ) ≤ E)
    (hA : (∫ x in G, f x^2 * Δ x^2 ∂μ) ≤ D)
    (hD : (∫ x in G, (f (φ x)-f x)^2 ∂μ) ≤ D)
    (hL : (∫ x in G, f x^2 * K (φ x)^2 ∂μ) ≤ L)
    (hbad : (∫ x in k \ G, f (φ x)^2 ∂μ) ≤ m) :
    |(∫ x in k, f x^2 * a x (V x) ∂μ) - (∫ x in G, f x^2 * a x (V (φ x)) ∂μ)| ≤
      B * (E + L + D + D) + B * (τ⁻¹ * E + τ*m) := by
  let I := fun x => f x^2 * a x (V x)
  let J := fun x => f x^2 * a x (V (φ x))
  let P := fun x => f (φ x)^2 * K (φ x)^2
  let Q := fun x => f x^2 * K (φ x)^2
  let R := fun x => (f (φ x)-f x)^2
  let A := fun x => f x^2 * Δ x^2
  let U := fun x => f (φ x)^2
  have hif : IntegrableOn I k μ := full_turn_integrable hk ((hf.pow 2).mul (ha.clm_apply hV))
  have hiJ : IntegrableOn J k μ := full_turn_integrable hk
    ((hf.pow 2).mul (ha.clm_apply (hV.comp hφ.continuousOn hm)))
  have hie : IntegrableOn (fun x => f x^2 * K x^2) k μ :=
    full_turn_integrable hk ((hf.pow 2).mul (hK.pow 2))
  obtain ⟨hiI,hI⟩ := full_turn_swap hp hif
  obtain ⟨hiP,hP⟩ := full_turn_swap hp hie
  have hiP' : IntegrableOn P k μ := hiP
  have hP' : (∫ x in k, P x ∂μ) ≤ E := hP.trans_le he
  have hgood : |(∫ x in G, I (φ x) ∂μ) - (∫ x in G, J x ∂μ)| ≤ B * (E + L + D + D) := by
    have ip := hiP'.mono_set hg
    have iq : IntegrableOn Q G μ := (full_turn_integrable hk
      ((hf.pow 2).mul ((hK.comp hφ.continuousOn hm).pow 2))).mono_set hg
    have ir : IntegrableOn R G μ := (full_turn_integrable hk
      (((hf.comp hφ.continuousOn hm).sub hf).pow 2)).mono_set hg
    have ia : IntegrableOn A G μ := (full_turn_integrable hk
      ((hf.pow 2).mul (hΔ.pow 2))).mono_set hg
    have hbnd : (∫ x in G, P x ∂μ) ≤ E :=
      (setIntegral_mono_set hiP' (Eventually.of_forall fun x => by unfold P; positivity)
        (Eventually.of_forall fun _ h => hg h)).trans hP'
    have iI : IntegrableOn (fun x => I (φ x)) G μ := hiI.mono_set hg
    rw [← integral_sub iI (hiJ.mono_set hg)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae
      (iI.sub (hiJ.mono_set hg)).abs ((((ip.add iq).add ir).add ia).const_mul B) ?_).trans ?_)
    · filter_upwards [ae_restrict_mem hG] with x hx using
        full_turn_shift_point hB (hb _ (hm (hg hx))) (hl x hx) (hv _ (hm (hg hx)))
    rw [integral_const_mul,integral_add' ((ip.add iq).add ir) ia,
      integral_add' (ip.add iq) ir,integral_add' ip iq]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hbnd hL) hD) hA) hB
  have hb' : |∫ x in k \ G, I (φ x) ∂μ| ≤ B * (τ⁻¹ * E + τ*m) := by
    have hkG : k \ G ⊆ k := sdiff_subset
    have hpG := hiP'.mono_set hkG
    have huG : IntegrableOn U (k \ G) μ :=
      (full_turn_integrable hk ((hf.comp hφ.continuousOn hm).pow 2)).mono_set hkG
    have hp' : (∫ x in k \ G, P x ∂μ) ≤ E :=
      (setIntegral_mono_set hiP' (Eventually.of_forall fun x => by unfold P; positivity)
        (Eventually.of_forall fun _ h => hkG h)).trans hP'
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae
      (hiI.mono_set hkG).abs (((hpG.const_mul τ⁻¹).add (huG.const_mul τ)).const_mul B)
      ?_).trans ?_)
    · filter_upwards [ae_restrict_mem (hk.measurableSet.diff hG)] with x hx using
        full_turn_bad_point hB (hb _ (hm hx.1)) (hv _ (hm hx.1)) hτ
    rw [integral_const_mul,integral_add' (hpG.const_mul _) (huG.const_mul _),
      integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp' (by positivity))
      (mul_le_mul_of_nonneg_left hbad hτ.le)) hB
  have hi' : IntegrableOn (fun x => I (φ x)) k μ := hiI
  rw [setIntegral_sdiff hG hi' hg,hI] at hb'
  exact (abs_sub_le (∫ x in k, I x ∂μ) (∫ x in G, I (φ x) ∂μ) (∫ x in G, J x ∂μ)).trans
    ((add_le_add hb' hgood).trans_eq (add_comm _ _))


private theorem full_turn_rate_data (hs : embedded_surface S) (hks : k ⊆ S)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id) (hm : ∀ t, MapsTo (Φ t) k k)
    (hd : ∀ x ∈ k, ∀ t, HasDerivAt (fun z => Φ z x) (tubeCross (N (Φ t x)) (Φ t x)) t)
    (hT : 0 < T) :
    let V := fun x => svShape S N x (tubeCross (N x) x)
    ContinuousOn V k ∧ (∀ x ∈ k, ‖V x‖ ≤ ‖x‖ * gapBaseCurvature S x) ∧
      (∀ x ∈ k, ∀ t ∈ Icc 0 T, ‖N (Φ t x) - N x‖ ≤ fullTurnCost S Φ T x) ∧
      ∀ x ∈ k, IntegrableOn (fun t => V (Φ t x)) (Ioc 0 T) ∧
        (∫ t in Ioc 0 T, V (Φ t x)) = N (Φ T x) - N x := by
  intro V
  have hV : ContinuousOn V k := ((full_turn_shape_continuous hs hc hn).mono hks).clm_apply
    ((tubeCrossL.continuous.comp_continuousOn (hc.mono hks)).clm_apply continuousOn_id)
  let K := fun x => ‖x‖ * gapBaseCurvature S x
  have hK : ContinuousOn K k := continuous_norm.continuousOn.mul
    ((continuousOn_gapBaseCurvature hs).mono hks)
  have hc' (x) : Continuous (fun t => Φ t x) := hφ.comp (continuous_id.prodMk continuous_const)
  have hrate (x) (hx : x ∈ k) (t : ℝ) :
      HasDerivAt (fun s => N (Φ s x)) (V (Φ t x)) t ∧ ‖V (Φ t x)‖ ≤ K (Φ t x) :=
    full_turn_normal_rate (a := t-1) (b := t+1) (X := fun s => Φ s x) hs hc hn
      (fun s _ => hks (hm s hx)) (fun s _ => hd x hx s) t (by constructor <;> linarith)
  have hinc (x) (hx : x ∈ k) (s : ℝ) (hs : 0 ≤ s) :
      IntegrableOn (fun t => V (Φ t x)) (Ioc 0 s) ∧
        (∫ t in Ioc 0 s, V (Φ t x)) = N (Φ s x) - N x := by
    have H := IntrinsicFlux.flux_arc_ftc (F := fun u => N (Φ u x))
      (V := fun u => V (Φ u x)) (b := fun u => K (Φ u x)) hs
      (hc.comp (hc' x).continuousOn (fun u _ => hks (hm u hx)))
      (hK.comp (hc' x).continuousOn (fun u _ => hm u hx)) (fun t _ => hrate x hx t)
    simpa only [h0,id_eq] using H
  refine ⟨hV,fun x hx => ?_,?_,fun x hx => hinc x hx T hT.le⟩
  · simpa only [h0,id_eq,K] using (hrate x hx 0).2
  intro x hx t ht
  rw [← (hinc x hx t ht.1).2]
  have hi : IntegrableOn (fun z => K (Φ z x)) (Ioc 0 T) :=
    (hK.comp (hc' x).continuousOn (fun z _ => hm z hx)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
  refine (norm_integral_le_of_norm_le (hi.mono_set hsub)
    (Eventually.of_forall fun s => (hrate x hx s).2)).trans ?_
  exact setIntegral_mono_set hi
    (Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (gapBaseCurvature_nonneg _ _))
    (Eventually.of_forall fun _ h => hsub h)

private theorem full_turn_shift_sum [IsFiniteMeasure ((μ).restrict k)] {a : E3 → Cov} {I C : ℝ}
    (hk : IsCompact k) (hg : G ⊆ k) (hG : MeasurableSet G)
    (hf : ContinuousOn f k) (ha : ContinuousOn a k) (hV : ContinuousOn V k)
    (hφ : Continuous (Function.uncurry Φ)) (hm : ∀ t, MapsTo (Φ t) k k) (hT : 0 < T)
    (hinc : ∀ x ∈ k, IntegrableOn (fun t => V (Φ t x)) (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, V (Φ t x)) = N (Φ T x) - N x)
    (hpt : ∀ t ∈ Icc 0 T, |I - (∫ x in G, f x^2 * a x (V (Φ t x)) ∂μ)| ≤ C) :
    |I - (∫ x in G, f x^2 * a x (N (Φ T x) - N x) ∂μ) / T| ≤ C := by
  have : IsFiniteMeasure ((μ).restrict G) :=
    isFiniteMeasure_of_le ((μ).restrict k) (Measure.restrict_mono hg le_rfl)
  let J := fun x t => f x^2 * a x (V (Φ t x))
  have hi : Integrable (Function.uncurry J) (((μ).restrict G).prod (volume.restrict (Ioc 0 T))) := by
    have hfst : MapsTo Prod.fst (k ×ˢ Icc 0 T) k := fun _ h => h.1
    have hj : ContinuousOn (Function.uncurry J) (k ×ˢ Icc 0 T) :=
      ((hf.comp continuous_fst.continuousOn hfst).pow 2).mul
        ((ha.comp continuous_fst.continuousOn hfst).clm_apply
        (hV.comp (hφ.comp continuous_swap).continuousOn (fun p h => hm p.2 h.1)))
    have hu := (hj.integrableOn_compact («μ» := ((μ).restrict k).prod volume)
      (hk.prod isCompact_Icc)).mono_set (prod_mono hg Ioc_subset_Icc_self)
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_restrict hG,inter_eq_left.mpr hg] at hu
    exact hu
  have hJ : (∫ t in Ioc 0 T, (∫ x in G, J x t ∂μ)) =
      ∫ x in G, f x^2 * a x (N (Φ T x) - N x) ∂μ := by
    rw [← integral_integral_swap hi]
    apply setIntegral_congr_fun hG
    intro x hx
    obtain ⟨hi',he⟩ := hinc x (hg hx)
    dsimp only [J]
    rw [integral_const_mul,(a x).integral_comp_comm hi',he]
  have hbound : |∫ t in Ioc 0 T, I - (∫ x in G, J x t ∂μ)| ≤ ∫ _ in Ioc 0 T, C := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hpt t (Ioc_subset_Icc_self ht)
  have hiJ : IntegrableOn (fun t => ∫ x in G, J x t ∂μ) (Ioc 0 T) := hi.integral_prod_right
  rw [integral_sub (integrable_const _) hiJ,hJ,setIntegral_const,setIntegral_const,
    Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul,smul_eq_mul] at hbound
  rw [← mul_div_cancel_left₀ I hT.ne',← sub_div,abs_div,abs_of_pos hT,div_le_iff₀ hT,mul_comm C]
  exact hbound

/-- The good-set endpoint formula with a quantitative error. For an
energy bound E and transport cost D of order θ², take τ = θ/σ, with
σ fixed before θ tends to zero. Then the only term of order σ θ
comes from τ⁻¹ E. -/
theorem full_turn_angular_shift (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E3) 1 \ {(0 : E3)}))
    (hk : IsCompact k) (hks : k ⊆ S) (hf : ContinuousOn f k)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id)
    (hm : ∀ t, MapsTo (Φ t) k k)
    (hP : ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k))
    (hd : ∀ x ∈ k, ∀ t, HasDerivAt (fun z => Φ z x) (tubeCross (N (Φ t x)) (Φ t x)) t)
    (hT : 0 < T) (hl : 0 < l) (hε : ε ≤ 1) (hτ : 0 < τ)
    (hB : 0 ≤ B) (hβ : ContinuousOn β (sphere 0 1))
    (hb : ∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B)
    (hlip : ∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖)
    (hE : (∫ x in k, f x^2 * (‖x‖ * gapBaseCurvature S x)^2 ∂μ) ≤ E)
    (hA : (∫ x in k, f x^2 * min 1 (fullTurnCost S Φ T x)^2 ∂μ) ≤ D)
    (hD : ∀ t ∈ Icc 0 T, (∫ x in k, (f (Φ t x) - f x)^2 ∂μ) ≤ D)
    (hbad : (∫ x in k \ fullTurnGood S k Φ T l ε, f x^2 ∂μ) ≤ m) :
    let G := fullTurnGood S k Φ T l ε
    let V := fun x => svShape S N x (tubeCross (N x) x)
    |(∫ x in k, f x^2 * β (N x) (V x) ∂μ) -
      (∫ x in G, f x^2 * β (N x) (N (Φ T x) - N x) ∂μ) / T| ≤
      B * (E + 2*(E + (l⁻¹)^2*D) + D + D) + B * (τ⁻¹ * E + τ*(2*(m+D))) := by
  intro G V
  have h₀ : (0 : E3) ∉ k := fun h => (hp.1 (hks h)).2 rfl
  have := full_turn_finite_radial hs hk hks h₀
  have hG := full_turn_good_measurable hs hp hk hks hφ hm T l ε
  have hg : G ⊆ k := fun _ h => h.1
  have ha : ContinuousOn (β ∘ N) k := hβ.comp (hc.mono hks)
    (fun x hx => mem_sphere_zero_iff_norm.mpr (hn x (hks hx)).1)
  have hK : ContinuousOn (fun x => ‖x‖ * gapBaseCurvature S x) k :=
    continuous_norm.continuousOn.mul ((continuousOn_gapBaseCurvature hs).mono hks)
  obtain ⟨hV,hv,hinc,hfinal⟩ := full_turn_rate_data hs hks hc hn hφ h0 hm hd hT
  refine full_turn_shift_sum hk hg hG hf ha hV hφ hm hT hfinal ?_
  intro t ht
  obtain ⟨hgΔ,hgD,hgK,hgB⟩ := full_turn_good_transport hs hp hk hks hf hφ hm hP
    hl hε hE hA hD hbad t ht
  refine full_turn_shift_at hk hG hg hf hK hV ha (full_turn_cost_continuous hs hk hks hφ hm T)
    (hφ.comp (continuous_const.prodMk continuous_id)) (hm t) (hP t) hB hτ
    (fun x hx => hb _ (hn _ (hks hx)).1) hv ?_ hE hgΔ hgD hgK hgB
  intro x hx
  exact (hlip _ _ (hn _ (hks (hm t (hg hx)))).1 (hn _ (hks (hg hx))).1).trans
    (mul_le_mul_of_nonneg_left (hinc x (hg hx) t ht) hB)

end RemovableSingularityLean.StableRemoval
