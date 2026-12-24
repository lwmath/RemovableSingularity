/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRetained
import RemovableSingularityLean.IntrinsicFlux.FluxTailIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxRayContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import RemovableSingularityLean.LocalGeometry.PolarComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The discarded part of a minimizing fan

§5. Off the retained halves, a radial section lies
in the last half of its own interval. The Jacobi comparison gives
monotonicity of the angular speed. The terminal trace and the cell
energy thus control the weighted area of the discarded part.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory Filter LocalGeometry OneSidedCurvature
open scoped ENNReal Real RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

private theorem flux_tail_fubini {D : Set Q} {f g : Q → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hm : MeasurableSet D) (hsub : ∀ q ∈ D, q.2 ∈ Ioc (-π) π)
    (hg : AEMeasurable g (volume.restrict D))
    (h : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      (∫⁻ r in {r | (r,θ) ∈ D}, f (r,θ)) ≤
        E 16 * (w θ + ∫⁻ r in {r | (r,θ) ∈ D}, g (r,θ))) :
    (∫⁻ q in D, f q) ≤ E 16 * ((∫⁻ θ in Ioc (-π) π, w θ) + ∫⁻ q in D, g q) := by
  have slice (u : Q → ℝ≥0∞) (θ : ℝ) :
      (∫⁻ r, D.indicator u (r,θ)) = ∫⁻ r in {r | (r,θ) ∈ D}, u (r,θ) := by
    have hs : MeasurableSet {r | (r,θ) ∈ D} :=
      hm.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro r
    by_cases hr : (r,θ) ∈ D <;> simp [hr]
  have hg' : AEMeasurable (D.indicator g) (volume.prod volume) :=
    (aemeasurable_indicator_iff hm).mpr hg
  rw [← lintegral_indicator hm,← lintegral_indicator hm,← lintegral_indicator measurableSet_Ioc,
    Measure.volume_eq_prod,lintegral_prod_symm _ hg',← lintegral_add_right' _ hg'.lintegral_prod_left',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_prod_swap (D.indicator f)]
  refine le_trans (lintegral_prod_le _) (lintegral_mono_ae ?_)
  filter_upwards [h] with θ hθ
  change (∫⁻ r, D.indicator f (r,θ)) ≤
    E 16 * ((Ioc (-π) π).indicator w θ + ∫⁻ r, D.indicator g (r,θ))
  rw [slice,slice]
  by_cases ha : θ ∈ Ioc (-π) π
  · rw [indicator_of_mem ha]
    exact hθ ha
  have he : {r | (r,θ) ∈ D} = ∅ := eq_empty_of_forall_notMem fun _ hr => ha (hsub _ hr)
  rw [he,setLIntegral_empty]
  exact zero_le

private theorem flux_tail_density {S U : Set E3} {p a b : E3} {A : Q → E3 × E3}
    {d δ G θ l T : ℝ} (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, A (0,φ) = (p,rayDirection a b φ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hceil : ∀ u ∈ Ico 0 (2*d), massGauss S (A (u,θ)).1 ≤ G)
    (hl : 0 < l) (hT : T < 2*d) :
    let j := fun t => fluxPolarDensity A (t,θ)
    ContinuousOn j (Icc l T) ∧ MonotoneOn j (Icc l T) := by
  intro j
  obtain ⟨J,M,hjac⟩ := hA.jacobi hδ (mul_pos two_pos hd) hs hp ho h0 ha hb hab
  obtain ⟨hj,hm,_,he⟩ := hjac θ
  let k := fun t => J (t,θ)
  let m := fun t => M (t,θ)
  have hi : Icc 0 T ⊆ Ico 0 (2*d) := fun _ h => ⟨h.1,h.2.trans_lt hT⟩
  have hk (t) (h : t ∈ Icc 0 T) : HasDerivAt k (m t) t := (he t (hi h)).1
  have hm' (t) (h : t ∈ Icc 0 T) : 0 < m t := by
    have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 (hi h).2.le 2) hG).trans hsmall
    exact polar_jacobi_deriv_pos hj hm hk (fun r hr => (he r (hi hr)).2.1)
      hG (fun r hr => hceil r (hi hr)) h (by linarith only [hc])
  have hc : ContinuousOn k (Icc 0 T) := fun t h => (hk t h).continuousAt.continuousWithinAt
  have hmono : MonotoneOn k (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := m) (convex_Icc 0 T) hc
      (fun t h => (hk t (interior_subset h)).hasDerivWithinAt)
      (fun t h => (hm' t (interior_subset h)).le)
  have hsub : Icc l T ⊆ Icc 0 T := Icc_subset_Icc_left hl.le
  have hEq (t) (h : t ∈ Icc l T) : j t = k t := by
    have hpos : 0 ≤ k t :=
      hj.symm.trans_le (hmono (left_mem_Icc.mpr ((hsub h).1.trans h.2)) (hsub h) (hsub h).1)
    have hsq := (he t (hi (hsub h))).2.2.2.2
    rw [real_inner_self_eq_norm_sq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) hpos).mp hsq
  refine ⟨(hc.mono hsub).congr hEq,?_⟩
  intro x hx y hy hxy
  rw [hEq x hx,hEq y hy]
  exact hmono (hsub hx) (hsub hy) hxy

theorem flux_tail_cell {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {f : E3 → ℝ} (hl : LocallyLipschitzOn S f) :
    let s := fluxRadius S P d k
    let w := fun x => f x ^ 2 / s x ^ 2
    let I := fluxParams S P d k p (A p)
    let X := fun q => (A p q).1
    (∫⁻ q in I, (fluxEarly S P V d k A T)ᶜ.indicator (fun x => E (w x)) (X q) *
      E (fluxPolarDensity (A p) q)) ≤
      E 16 * (fluxScalarTrace (fun x => f x ^ 2 / s x) X (T p) +
        ∫⁻ q in I, fluxEnergy S f (X q) * E (fluxPolarDensity (A p) q)) := by
  intro s w I X
  let l := k * cappedRadius S d p / 20
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  have hl' : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  obtain ⟨j,m,hjac,hinv⟩ :=
    flux_regular_jacobi hs hproper ho hpos hδ hd hd' hG hsmall hA h0 ha hb hab hGauss
  have hm : MeasurableSet I := by
    obtain ⟨C,hC,hcov⟩ := flux_params_sigma hs hp.1 hk hδ hA (fun θ => congrArg Prod.fst (h0 θ))
    unfold I
    rw [← hcov]
    exact MeasurableSet.iUnion fun n => (hC n).measurableSet
  have hsub : I ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl'.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have hgram (q) (h : q ∈ I) : let L := fderiv ℝ X q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧ 0 < ⟪L (0,1), L (0,1)⟫ := by
    obtain ⟨h₁,h₂,hj,_,hlow⟩ := hjac q.2 q.1 (Ioo_subset_Ico_self (hsub h).1)
    exact ⟨h₁,h₂,(sq_pos_of_pos ((half_pos (hsub h).1.1).trans_le hlow)).trans_eq hj.symm⟩
  obtain ⟨hg,hder⟩ := flux_energy_ae hs hδ hA hm hsub hgram hl (fun q h => by
    obtain ⟨_,F,hf,hF,_,hback⟩ := hinv q (hsub h).1
    exact ⟨F,hf,hF,hback.mono fun _ hy => hy.2⟩)
  have hjm : Measurable (fluxPolarDensity (A p)) :=
    (measurable_fderiv_apply_const ℝ X (0,1)).norm
  refine flux_tail_fubini (w := fun θ => fluxScalarWeight (fun x => f x ^ 2 / s x) X (T p θ,θ))
    hm (fun _ h => h.1.2) (hg.mul hjm.ennreal_ofReal.aemeasurable) ?_
  filter_upwards [hder] with θ hder' hθ
  obtain ⟨hT,hrad,_⟩ := hstop θ hθ
  have hslice : {t | (t,θ) ∈ I} = Ioc l (T p θ) := (flux_params_slice hθ hT.2 hl' hrad).1
  have hq (t) (ht : t ∈ Ioc l (T p θ)) : (t,θ) ∈ I :=
    show t ∈ {r | (r,θ) ∈ I} from hslice.symm ▸ ht
  have hceil (u) (h : u ∈ Ico 0 (2*d)) : massGauss S (A p (u,θ)).1 ≤ G := by
    refine hGauss _ (hA u ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2⟩ θ).1.1 ?_
    rcases h.1.eq_or_lt with he|hu
    · rw [← he,h0]
      exact mem_closedBall_zero_iff.mpr (hpos.le.trans (by norm_num))
    exact (hinv (u,θ) ⟨hu,h.2⟩).1
  obtain ⟨hc,hm'⟩ := flux_tail_density hs hproper ho hd hδ hA h0 ha hb hab hG hsmall hceil hl' hT.2
  obtain ⟨⟨L,hL⟩,_⟩ := flux_ray_test (θ := θ) hs hδ hA hl' hT.2 hl
  have hrad' (t) (ht : t ∈ Icc l (T p θ)) : s (X (t,θ)) = l + t :=
    (hrad t ⟨hl'.le.trans ht.1,ht.2.trans_lt hT.2⟩).mpr ht.2
  rw [hslice]
  refine le_trans ?_ ((flux_tail_integral hl' hT.1 hc hm' (fun _ _ => norm_nonneg _) hL).trans ?_)
  · let D := Ioc (T p θ/2) (T p θ)
    let F := fun t => E (f (X (t,θ))^2 / (l+t)^2) * E (fluxPolarDensity (A p) (t,θ))
    refine le_trans (b := ∫⁻ t, D.indicator F t) ?_ (lintegral_indicator measurableSet_Ioc F).le
    refine le_trans (setLIntegral_mono' measurableSet_Ioc ?_) (setLIntegral_le_lintegral _ _)
    intro t ht
    by_cases he : X (t,θ) ∈ fluxEarly S P V d k A T
    · rw [indicator_of_notMem (notMem_compl_iff.mpr he),zero_mul]
      exact zero_le
    have hD : t ∈ D := ⟨lt_of_not_ge (fun h => he ⟨p,hp,(t,θ),hq t ht,h,rfl⟩),ht.2⟩
    rw [indicator_of_mem (mem_compl he),indicator_of_mem hD]
    unfold F w
    rw [hrad' t (Ioc_subset_Icc_self ht)]
  refine mul_le_mul_right (add_le_add (le_of_eq ?_) (lintegral_mono_ae ?_)) _
  · have ht := (le_mul_of_one_le_left hl'.le one_le_two).trans hT.1
    unfold fluxScalarWeight
    rw [ENNReal.ofReal_mul' (norm_nonneg _),← hrad' _ (right_mem_Icc.mpr ht)]
    rfl
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hder'] with t hd' ht
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hd' (hq t ht)) 2
  rw [sq_abs] at hsq
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (hsq.trans (le_add_of_nonneg_right (by positivity)))) _

end RemovableSingularityLean.IntrinsicFlux
