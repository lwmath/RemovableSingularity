/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxFanArea
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Comparison of polar and surface measures on a selected cell

§7. On the active radial interval, the polar
Jacobian is at least half the core radius. This permits pulling
back surface L² convergence to the parameter region. The comparison
constant is used only for a fixed cell.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped Topology ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


private theorem band_curl_scale_comparison {I : Set Q} {X : Q → E3}
    {S : Set E3} {j : Q → ℝ} {a : ℝ} (ha : 0 < a) (hm : MeasurableSet I)
    (hc : ContinuousOn X I) (hS : MapsTo X I S) (hj : ∀ q ∈ I, a ≤ j q)
    (harea : ∀ u : E3 → ℝ≥0∞, (∫⁻ y in X '' I, u y ∂μ) =
      E svAreaFactor * ∫⁻ q in I, u (X q) * E (j q)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ Measure.map X (volume.restrict I) ≤ C • (μ).restrict S := by
  let c := E svAreaFactor * E a
  have hc' : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr svAreaFactor_pos).ne'
    (ENNReal.ofReal_pos.mpr ha).ne'
  have hf : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨c⁻¹,ENNReal.inv_ne_top.mpr hc',Measure.le_iff.mpr fun B hB => ?_⟩
  let w := B.indicator (fun _ => (1:ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator hB
  have h : c * (Measure.map X (volume.restrict I)) B ≤ (μ).restrict S B := by
    refine le_trans ?_ (Measure.restrict_mono_set μ hS.image_subset B)
    have h₁ := harea w
    have h₂ := lintegral_map' (show AEMeasurable w (Measure.map X (volume.restrict I))
      from hw.aemeasurable)
      (hc.aemeasurable hm)
    rw [show (∫⁻ y in X '' I, w y ∂μ) = (μ).restrict (X '' I) B by
      unfold w
      rw [lintegral_indicator hB,setLIntegral_one]] at h₁
    rw [show (∫⁻ y, w y ∂Measure.map X (volume.restrict I)) =
        (Measure.map X (volume.restrict I)) B by
      unfold w
      rw [lintegral_indicator hB,setLIntegral_one]] at h₂
    unfold c
    rw [h₁,h₂,mul_assoc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_mono' hm ?_) _
    intro q hq
    rw [mul_comm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hj q hq)) _
  rw [smul_apply,smul_eq_mul]
  exact (le_of_eq (by rw [← mul_assoc,ENNReal.inv_mul_cancel hc' hf,one_mul] :
    (Measure.map X (volume.restrict I)) B = c⁻¹ * (c * (Measure.map X (volume.restrict I)) B))).trans
    (mul_le_mul_right h _)

variable {S U V K P : Set E3} {H d k G : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_curl_scale_polar (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let X := fun q => (A p q).1
    let I := fluxParams S P d k p (A p)
    0 < l ∧ MeasurableSet I ∧ volume I < ⊤ ∧ ContinuousOn X I ∧ MapsTo X I S ∧
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ Measure.map X (volume.restrict I) ≤ C • (μ).restrict S) ∧
      (∀ q ∈ I, ‖(A p q).2‖ = 1 ∧
        ⟪gapBaseNormal S (X q) (X q),(A p q).2⟫ = 0 ∧ ContDiffAt ℝ 1 (fun t => (A p t).2) q) ∧
      ∀ θ ∈ Ioc (-π) π, l ≤ T p θ ∧ {t | (t,θ) ∈ I} = Ioc l (T p θ) ∧
        ∀ t ∈ Icc l (T p θ), X (t,θ) ∈ S ∧ HasDerivAt (fun r => X (r,θ)) (A p (t,θ)).2 t := by
  intro l X I
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,hinj⟩,_,_,_,hstop⟩ := hfan p hp'
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp'.1).1)) (by norm_num)
  have hpos := mem_ball_zero_iff.mp (hK (hPK hp'.1).2)
  obtain ⟨j,_,hjac,_⟩ :=
    flux_regular_jacobi hs hp ho hpos hδ hd hd' hG hsmall hA h0 ha hb hab hGauss
  have h₀ (θ) : (A p (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hσ := flux_params_sigma hs hp'.1 hk hδ hA h₀
  have hm : MeasurableSet I := by
    obtain ⟨C,hC,hcov⟩ := hσ
    unfold I
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hC n).measurableSet
  have hsub : I ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  let J := fluxPolarDensity (A p)
  have hgram (q) (h : q ∈ I) : let L := fderiv ℝ X q
      ⟪L (1,0),L (1,0)⟫ = 1 ∧ ⟪L (1,0),L (0,1)⟫ = 0 ∧
      ⟪L (0,1),L (0,1)⟫ = J q^2 ∧ q.1/2 ≤ J q := by
    obtain ⟨h₁,h₂,hj,_,hlow⟩ := hjac q.2 q.1 (Ioo_subset_Ico_self (hsub h).1)
    rw [real_inner_self_eq_norm_sq] at hj
    have he : J q = j q := (sq_eq_sq₀ (norm_nonneg _)
      ((half_pos (hsub h).1.1).trans_le hlow).le).mp hj
    exact ⟨h₁,h₂,real_inner_self_eq_norm_sq _,hlow.trans_eq he.symm⟩
  have hdist (q) (h : q ∈ I) :=
    flux_params_distance hs (hPK.trans inter_subset_left) hp'.1 hk hδ hA h₀ h
  have hi (q) (h : q ∈ I) := hA q.1
    ⟨(neg_lt_zero.mpr hδ).trans (hsub h).1.1,(hsub h).1.2⟩ q.2
  have hc : ContinuousOn X I := fun q h => (hi q h).2.continuousAt.fst.continuousWithinAt
  have hS : MapsTo X I S := fun q h => (hi q h).1.1
  have hj (q) (hq : q ∈ I) : l/2 ≤ J q :=
    (div_le_div_of_nonneg_right hq.1.1.1.le (by norm_num)).trans (hgram q hq).2.2.2
  have ht : I ⊆ Icc 0 (2*d) ×ˢ Icc (-π) π :=
    fun _ h => ⟨Ioo_subset_Icc_self (hsub h).1,Ioc_subset_Icc_self (hsub h).2⟩
  refine ⟨hl,hm,lt_of_le_of_lt (measure_mono ht)
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top),hc,hS,
    band_curl_scale_comparison (half_pos hl) hm hc hS hj
      (flux_fan_area hs hp ho hδ hA h0 hinj hσ hsub hdist hgram).2,?_,?_⟩
  · intro q hq
    have hpos' := hA.position (r := q.1)
      ⟨(neg_lt_zero.mpr hδ).trans (hsub hq).1.1,(hsub hq).1.2⟩ q.2
    refine ⟨(hi q hq).1.2.1,?_,(hi q hq).2.snd⟩
    obtain ⟨f,hf,he⟩ := exists_tangent_equation hs (hS hq)
    rw [he]
    apply ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 _).mp
    let γ := fun r => X (r,q.2)
    have hd' : HasDerivAt γ (A p q).2 q.1 := hpos'.2.2.2.1
    have hg : HasDerivAt (f ∘ γ) 0 q.1 := by
      refine (hasDerivAt_const q.1 (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hpos'.2.2.1,hd'.continuousAt.eventually hf.2.2] with z hz hz'
      exact hz'.mp hz
    exact ((((contMDiffAt_iff_contDiffAt.mp hf.1).differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt q.1 hd').unique hg
  intro θ hθ
  obtain ⟨hT,hrad,_⟩ := hstop θ hθ
  change T p θ ∈ Ico (2*l) (2*d) at hT
  refine ⟨by linarith only [hT.1,hl],(flux_params_slice (A := A p) (P := P) (p := p)
    (k := k) hθ hT.2 hl hrad).1,?_⟩
  intro t ht
  have h := hA.position (r := t)
    ⟨(neg_lt_zero.mpr hδ).trans (hl.trans_le ht.1),ht.2.trans_lt hT.2⟩ θ
  exact ⟨h.2.2.1.self_of_nhds,h.2.2.2.1⟩

end RemovableSingularityLean.Weights
