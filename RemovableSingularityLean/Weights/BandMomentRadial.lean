/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentEnd
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxEnergyAE
import RemovableSingularityLean.IntrinsicFlux.FluxImageSum
import RemovableSingularityLean.IntrinsicFlux.FluxLevelNull
import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.IntrinsicFlux.FluxRayContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxStrip
import RemovableSingularityLean.IntrinsicFlux.FluxTerminalJacobi
import RemovableSingularityLean.IntrinsicFlux.FluxTraceIntegral
import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weighted field trace on the selected geodesic cells

§7. Use the same angular measure as the flux sign.
The last sixteenth of each radius remains within the selected cell.
The Jacobi comparison on that segment replaces the boundary estimate
on the core circle. Integrate over the disjoint interiors and retain
the normalization from the area formula.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

private theorem band_moment_last_jacobi {S U : Set E3} {p a b : E3} {d δ H l T θ : ℝ}
    {A : Q → E3 × E3} (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hH : 0 ≤ H) (hsmall : H * (2*d)^2 ≤ 1/8)
    (hceil : ∀ u ∈ Ico 0 (2*d), massGauss S (A (u,θ)).1 ≤ H)
    (hl : 0 < l) (ht : T ∈ Ico (2*l) (2*d))
    (hcomp : ∀ t ∈ Icc l T, l+t ≤ 5/4 * cappedRadius S d (A (t,θ)).1) :
    ∀ t ∈ Icc (T - 1/16*(l+T)) T,
      fluxPolarDensity A (T,θ) ≤ 2*fluxPolarDensity A (t,θ) := by
  obtain ⟨J,M,hjac⟩ := hA.jacobi hδ (mul_pos two_pos hd) hs hp ho h0 ha hb hab
  obtain ⟨hj,hm,_,he⟩ := hjac θ
  let γ := fun t => (A (t,θ)).1
  have hγ (t) (h : t ∈ Icc 0 T) : MassUnitAt S γ (fun t => (A (t,θ)).2) t :=
    (hA t ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt ht.2⟩ θ).1
  obtain ⟨hn,hw⟩ := flux_terminal_jacobi hs hγ hl ht.1 hcomp
    (fun t => massGauss S (γ t)) (fun _ => rfl) ht.2 hH hsmall hj hm hceil
    (fun t h => (he t h).1) (fun t h => (he t h).2.1)
    (show (1/16:ℝ) ∈ Ioc 0 (1/16) from ⟨by norm_num,le_rfl⟩)
  have heq (t) (h : t ∈ Ico 0 (2*d)) (hpos : 0 ≤ J (t,θ)) :
      fluxPolarDensity A (t,θ) = J (t,θ) := by
    have hu := (he t h).2.2.2.2
    rw [real_inner_self_eq_norm_sq] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) hpos).mp hu
  intro t h
  have h₁ := hw t h
  have h₂ : 0 ≤ J (t,θ) := by linarith only [hn,h₁]
  rw [heq T ⟨by linarith only [hl,ht.1],ht.2⟩ hn,
    heq t ⟨by linarith only [hl,ht.1,h.1],h.2.trans_lt ht.2⟩ h₂]
  exact h₁

variable {S U V K P : Set E3} {H d k G : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
  {f : E3 → ℝ} {Y : E3 → E3} {D : E3 → ℝ} {M : ℝ}

private theorem band_moment_cell (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k)
    (hf : LocallyLipschitzOn S f) :
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    let X := fun q => (A p q).1
    let I := fluxParams S P d k p (A p)
    let w := fun x => f x^2 * s x * ‖Y x‖^2
    let g := bandMomentFieldEnergy S s f Y D M
    (∀ x ∈ S, f x ≠ 0 → s x * ‖Y x‖ ≤ M) →
    AEMeasurable (fun x => E (g x)) ((surfaceMeasure E3).restrict S) →
    (∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f (X (T p θ,θ)) ≠ 0 →
      let y := fun t => ‖Y (X (t,θ))‖
      AbsolutelyContinuousOnInterval y l (T p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T p θ) → |deriv y t| ≤ D (X (t,θ))) →
    E svAreaFactor * fluxScalarTrace w X (T p) ≤ E 64 * ∫⁻ y in X '' I, E (g y) ∂μ := by
  intro l s X I w g hM hg hY
  obtain ⟨_,hPK,_,_,_,_,hbnd,hlip,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,hinj⟩,_,_,_,hstop⟩ := hfan p hp'
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp'.1).1)) (by norm_num)
  have hpos := mem_ball_zero_iff.mp (hK (hPK hp'.1).2)
  obtain ⟨j,m,hjac,hinv⟩ :=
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
  have hJ (q) (h : q ∈ I) := (half_pos (hsub h).1.1).trans_le (hgram q h).2.2.2
  have hdif := (flux_energy_ae hs hδ hA hm hsub (fun q h =>
    ⟨(hgram q h).1,(hgram q h).2.1,(sq_pos_of_pos (hJ q h)).trans_eq (hgram q h).2.2.1.symm⟩)
    hf (fun q h => by
      obtain ⟨_,F,he,hF,_,hback⟩ := hinv q (hsub h).1
      exact ⟨F,he,hF,hback.mono fun _ hy => hy.2⟩)).2
  have hdist (q) (h : q ∈ I) :=
    flux_params_distance hs (hPK.trans inter_subset_left) hp'.1 hk hδ hA h₀ h
  refine flux_trace_integral (g := fun y => E (g y)) (j := J)
    (w := fun θ => fluxScalarWeight w X (T p θ,θ)) hs hp ho hδ hA h0 hinj hσ hsub
    hdist hgram ?_ ?_
  · have hi (q) (h : q ∈ I) := hA q.1
      ⟨(neg_lt_zero.mpr hδ).trans (hsub h).1.1,(hsub h).1.2⟩ q.2
    have hc : ContinuousOn X I :=
      fun q h => (hi q h).2.continuousAt.fst.continuousWithinAt
    exact flux_level_null hm hc (fun q h => (hi q h).1.1)
      (measurable_fderiv_apply_const ℝ X (0,1)).norm hJ
      (flux_fan_area hs hp ho hδ hA h0 hinj hσ hsub hdist hgram).2 hg
  filter_upwards [hdif,hY] with θ hf' hy hθ
  obtain ⟨ht,hrad,_⟩ := hstop θ hθ
  have he := (flux_params_slice (A := A p) (P := P) (p := p) (k := k) hθ ht.2 hl hrad).1
  obtain ⟨x,hx,hbuf,hmin⟩ := hp'.2
  have hV := flux_margin hd hx hbuf (fun y h => ⟨(hbnd y h).1,(hbnd y h).2.2.1⟩) hmin
  have hmap := (flux_strip hd hδ hA h₀ hV hlip θ).1
  have hi (t) (h : t ∈ Icc l (T p θ)) : t ∈ Ico 0 (2*d) :=
    ⟨hl.le.trans h.1,h.2.trans_lt ht.2⟩
  have hrad' (t) (h : t ∈ Icc l (T p θ)) := (hrad t (hi t h)).mpr h.2
  have hceil (u) (h : u ∈ Ico 0 (2*d)) : massGauss S (A p (u,θ)).1 ≤ G := by
    refine hGauss _ (hmap h).1 ?_
    rcases h.1.eq_or_lt with he|hu
    · rw [← he,h0]
      exact mem_closedBall_zero_iff.mpr (hpos.le.trans (by norm_num))
    exact (hinv (u,θ) ⟨hu,h.2⟩).1
  have hlast := band_moment_last_jacobi hs hp ho hd hδ hA h0 ha hb hab hG hsmall hceil hl ht
    (fun t h => (hrad' t h).symm.trans_le (hbnd _ (hmap (hi t h))).2.2.1)
  obtain ⟨⟨L,hL⟩,_⟩ := flux_ray_test (θ := θ) hs hδ hA hl ht.2 hf
  rw [he]
  refine band_moment_end (γ := fun t => X (t,θ)) (s := s) (f := f) (D := D) (Y := Y)
    (j := fun t => J (t,θ)) hl ht.1 hrad' (norm_nonneg _) hlast hL
    (fun t h => hM _ (hmap (hi t (Ioo_subset_Icc_self h))).1) ?_ (hy hθ)
  filter_upwards [hf'] with t h ht'
  apply h
  change t ∈ {r | (r,θ) ∈ fluxParams S P d k p (A p)}
  rw [he]
  exact Ioo_subset_Ioc_self ht'

/-- The selected fans give the precise angular trace used for the jump
estimate. No extra scalar weight or area factor is inserted into the
surface integral. -/
theorem band_moment_radial (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    (hf : LocallyLipschitzOn S f) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let w := fun x => f x^2 * s x * ‖Y x‖^2
    let g := bandMomentFieldEnergy S s f Y D M
    (∀ x ∈ S, f x ≠ 0 → s x * ‖Y x‖ ≤ M) →
    IntegrableOn g S μ →
    (∀ p ∈ Z, let l := k * cappedRadius S d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → f (A p (T p θ,θ)).1 ≠ 0 →
      let y := fun t => ‖Y (A p (t,θ)).1‖
      AbsolutelyContinuousOnInterval y l (T p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T p θ) → |deriv y t| ≤ D (A p (t,θ)).1) →
    svAreaFactor * (fluxTraceSum Z A T w).toReal ≤ 64 * ∫ x in S, g x ∂μ := by
  intro Z s w g hM hg hY
  have hm := hg.aemeasurable.ennreal_ofReal
  have ha (p) (h : p ∈ Z) := band_moment_cell (Y := Y) (D := D) hs hp ho hd hd' hk hK
    hsel hG hsmall hGauss h hf hM hm (hY p h)
  obtain ⟨hP,hPK,_,hsep,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hZ : Z ⊆ P := fun _ h => h.1
  choose! a b δ hδ _ha _hb _hab hA h0 _hinj using fun p (h : p ∈ Z) => (hfan p h).1
  have hu : E svAreaFactor * fluxTraceSum Z A T w ≤ E 64 * ∫⁻ y in S, E (g y) ∂μ := by
    have hi := flux_image_sum (δ := δ) (A := A) (f := fun _ => 0)
      (g := fun y => E (g y)) (C := E 64)
      hs hp ho (hPK.trans inter_subset_left) hd hk hsep (hP.subset hZ) hZ hδ hA
      (fun p h θ => congrArg Prod.fst (h0 p h θ))
      (fun p h θ hθ => by
        obtain ⟨ht,hrad,hend,hint,_⟩ := (hfan p h).2.2.2.2 θ hθ
        exact ⟨T p θ,ht.2,hrad,hend,fun t h => (hint t h).1⟩) (fun _ _ => by simp)
    unfold fluxTraceSum
    rw [← ENNReal.tsum_mul_left]
    exact hi.1 (fun p => E svAreaFactor * fluxScalarTrace w (fun q => (A p q).1) (T p)) ha
  have hn : 0 ≤ᵐ[(surfaceMeasure E3).restrict S] g := ae_of_all _ fun x => by
    change 0 ≤ g x
    unfold g bandMomentFieldEnergy fluxOrdinaryEnergy
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hg hn,← ENNReal.ofReal_mul (by norm_num)] at hu
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal svAreaFactor_pos.le,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg_of_ae hn))] at hr
  exact hr

end RemovableSingularityLean.Weights
