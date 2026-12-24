/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastEdgeData
public import RemovableSingularityLean.StableRemoval.RadialApplication
import RemovableSingularityLean.Weights.BandExponent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The contradiction along a sequence of stopping exponents

§7. Only the last moment needs a bound
uniform in the terminal exponent. The earlier moment bound can be
chosen after fixing the count and the levels. Each small parameter
need only occur arbitrarily close to zero in its prescribed order.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux Weights Asymptotics
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "μ" => radialMeasure

private theorem radial_last_sequence_limit {F : E3 → E3 → ℝ} {L β D η : ℝ}
    (hL : 0 < L) (hL' : L ≤ 1) (hb : 0 ≤ β) (hb' : β < 1) (hη : 0 < η)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {n e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hstable : stable F S P₀)
    (hc : ContinuousOn n S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (n x))
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪n x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed n x • (‖x‖ • tubeCross (n x) (e x)) = tubeCross (n x) x)
    (h : ∀ b : ℝ, 0 < b → ∃ θ : ℝ, θ ∈ Ioc (0:ℝ) b ∧
      ∃ (f : E3 → ℝ) (Γ : E3 → E3),
        (∃ J, LipschitzOnWith J f S) ∧ HasCompactSupport (S.domRestrict f) ∧
        (∫ x in S, f x^2 ∂μ) = 1 ∧
        (∫ x in S, f x^2 * relativeCurvatureRadius S x^(-(2+η)) ∂μ) ≤ D ∧
        (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ θ^2) ∧
        (∀ x ∈ S, ⟪n x,Γ x⟫ = 0) ∧
        IntegrableOn (radialDefect S f Γ) S μ ∧
        (∫ x in S, radialDefect S f Γ x ∂μ) ≤ θ^14 ∧
        ∃ (hY : MemLp (radialWeighted F n (fun x => fluxOrientedFrame (n x) (e x)) f Γ)
            2 ((μ).restrict S))
          (hX : MemLp (radialWeighted F n (fun x => fluxOrientedFrame (n x) (e x)) f
            (radialX F S n e)) 2 ((μ).restrict S)),
          ‖hY.toLp _ - θ • hX.toLp _‖ ≤ β * ‖hY.toLp _‖ + θ^3) :
    False := by
  choose θ ht hdata using fun i : ℕ => h ((1/2)^i) (by positivity)
  choose f Γ hall using hdata
  have hθ : Tendsto θ atTop (𝓝 0) := squeeze_zero (fun i => (ht i).1.le)
    (fun i => (ht i).2) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hr := radial_last_budget_small hθ
  have hd : (fun i => θ i ^ 3) =o[atTop] θ := by
    have hu : Tendsto (fun i => θ i ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hθ.pow 2
    simpa only [pow_succ,one_mul,pow_zero] using
      ((isLittleO_one_iff ℝ).mpr hu).mul_isBigO (isBigO_refl θ atTop)
  refine radial_application (f := f) (C := D) (Γ := Γ) hL hL' hh hf hell hs hp
    hstat hstable hc hn hme he hγ hη hθ ?_ ?_ hb hb' hr hd ?_ ?_
  · exact Eventually.of_forall fun i => ⟨(ht i).1,(hall i).1,(hall i).2.1,(hall i).2.2.1⟩
  · exact Eventually.of_forall fun i => (hall i).2.2.2.1
  · exact Eventually.of_forall fun i => (hall i).2.2.2.2.1
  refine Eventually.of_forall fun i => ?_
  obtain ⟨_,_,_,_,_,htan,hi,he',hy⟩ := hall i
  have h₁ : θ i ≤ 1 := (ht i).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact ⟨htan,hi,he'.trans (pow_le_pow_of_le_one (ht i).1.le h₁ (by decide)),hy⟩

private theorem radial_last_sequence_pick {p : ℝ → Prop} {u : ℝ} (hu : 0 < u)
    (hp : ∃ᶠ t in 𝓝[>] (0:ℝ), p t) :
    ∃ t ∈ Ioo (0:ℝ) u, p t :=
  ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) u from Ioo_mem_nhdsGT hu).and_frequently hp).exists

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem radial_last_sequence (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S k₀ : Set E3} (hk₀ : IsCompact k₀) (hsub : k₀ ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ k₀) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k₀)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {n e : E3 → E3} (hcn : ContinuousOn n S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (n x))
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (he' : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪n x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed n x • (‖x‖ • tubeCross (n x) (e x)) = tubeCross (n x) x)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk' : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (heven : Function.Even k) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hmon : Monotone ψ)
    (hl : ∀ z, z ≤ -1 → ψ z = 0) (hu : ∀ z, 0 ≤ z → ψ z = 1)
    {A η α β L K : ℝ} (hA : 0 ≤ A)
    (ha : 0 < α) (hab : α < β) (hb : β < 1)
    (hη : η ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (hL' : L ≤ 1) (hK : 0 ≤ K) :
    let F := fun y w => chartIntegrand φ G (y,w)
    (∀ y ∈ ball (0:E3) 1, ∀ v : E3, ‖v‖ = 1 →
      (L ≤ F y v ∧ F y v ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y v L⁻¹ ∧
      ∀ w : E3, ⟪v, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) v w w) →
    (∃ᶠ ϑ in 𝓝[>] (0:ℝ), ∃ᶠ J : ℝ in atTop, ∃ᶠ c in 𝓝[>] (0:ℝ),
      ∀ j : ℕ, (∀ l < j+1, ϑ < bandExponent α c l) → bandExponent α c (j+1) ≤ ϑ →
      ∃ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ : ℕ → ℝ, (∀ l, 0 < δ l) ∧
      (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) ∧
      ∃ K₀ C H : ℝ, 0 ≤ K₀ ∧ 1 ≤ C ∧ 8 ≤ H ∧
      ∃ᶠ τ in 𝓝[>] (0:ℝ), ∃ᶠ M : ℝ in atTop,
      let W := bandIterate S α ε M δ k J c
      let Φ := fun l => countPhi S (W l) k (bandExponent α c l) (δ (l+1)*M) J
      let B := fun l => bandMomentDensity S (W l) ψ η M δ l
      let U := countInterior S M δ
      0 < initialMass S α ε M ∧
      (∀ l < j+1, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
      (∀ l ≤ j+1, (∀ x ∈ countDomain S M δ l, 0 < W l x) ∧
        bandRegular E3 S (countDomain S M δ l) (W l)) ∧
      (∀ l < j+1, ∀ x ∈ countDomain S M δ l,
        relativeCurvatureRadius S x * ‖bandZ S (W l) (bandExponent α c l) x‖ ≤
          exp (2 * log (2 * α / ϑ)) * (1 + (A+1)*α + log (2 * α / ϑ))) ∧
      (∀ l ≤ j, IntegrableOn (B l) (U l) μ ∧ (∫ x in U l, B l x ∂μ) ≤ K₀) ∧
      (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (W l) k α J c ψ η C H τ) ∧
      (∫ x in countCore S M δ (j+1), W (j+1) x ∂μ) = 1 ∧
      IntegrableOn (B (j+1)) (U (j+1)) μ ∧ (∫ x in U (j+1), B (j+1) x ∂μ) ≤ K) →
    False := by
  intro F hell hsteps
  have hh : ∀ x z : E3, ∀ t : ℝ, F x (t • z) = |t| * F x z := chartIntegrand_smul φ hG
  have hf (x) (hx : x ∈ ball (0:E3) 1) (v : E3) (hv : v ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,v) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall hx)) hv
  refine radial_last_sequence_limit (D := 2/L^2*(K+1)) hL hL' (ha.trans hab).le hb (half_pos hη.1)
    hh hf hell hs hp hstat hstable hcn hn hme he' hγ ?_
  intro b hb'
  obtain ⟨ϑ,hϑ,hJs⟩ := radial_last_sequence_pick (lt_min ha hb') hsteps
  have hϑ' := hϑ.2.trans_le (min_le_left _ _)
  have ha' := (hab.trans hb).le
  let B := exp (2 * log (2 * α / ϑ)) * (1 + (A+1)*α + log (2 * α / ϑ))
  have hlog : 0 ≤ log (2 * α / ϑ) :=
    log_nonneg ((one_le_div hϑ.1).mpr (by linarith only [ha,hϑ']))
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨J₀,_,hJ₀⟩ := radial_last_edge_data hN hW he hG htarget hk₀ hsub hfin hball
    hs hp hstat hstable hcn hn hme he' hγ hk hsup hk' hone heven hB
    hϑ.1 hϑ' ha' hab hη hL hK hell
  obtain ⟨J,hcs,hJ⟩ := (hJs.and_eventually (eventually_ge_atTop J₀)).exists
  obtain ⟨c₀,hc₀,hc₁,hnext⟩ := hJ₀ J hJ
  obtain ⟨c,hc,hcounts⟩ := radial_last_sequence_pick
    (lt_min hc₀ (by have := hη.1; positivity : (0:ℝ) < (1/1000)*η/8)) hcs
  obtain ⟨hc',hcη⟩ := lt_min_iff.mp hc.2
  obtain ⟨N₀,hN₀,hfirst,hlo,hhi,hNc,_⟩ := band_stop hϑ.1 hϑ' hc.1 (hc'.le.trans hc₁)
  obtain _|j := N₀
  · exact (Nat.not_lt_zero _ hN₀).elim
  have hθ (l) (hl' : l < j+1) : bandExponent α c l ∈ Icc (ϑ/2) 1 := by
    refine ⟨(half_lt_self hϑ.1).le.trans (hfirst l hl').le,?_⟩
    have hc'' : c < 1 := hc'.trans_le (hc₁.trans (by norm_num))
    exact (mul_le_of_le_one_right ha.le (pow_le_one₀ (sub_pos.mpr hc'').le
      (sub_le_self 1 hc.1.le))).trans ha'
  let r := (ϑ/2)^3 / (3*(β/α))
  have hr : 0 < r := by
    have := hϑ.1
    have := ha.trans hab
    unfold r
    positivity
  have hsmall : 0 < min (ϑ^11) (r/√(L⁻¹)) := by have := hϑ.1; positivity
  obtain ⟨ε,hε,δ,hd,hδ,K₀,C,H,hK₀,hC,hH,hτs⟩ :=
    radial_last_sequence_pick hsmall (hcounts j hfirst hhi)
  have hε' : √(L⁻¹)*ε ≤ r := (le_div_iff₀' (by positivity : 0 < √(L⁻¹))).mp
    (hε.2.le.trans (min_le_right _ _))
  obtain ⟨τ₀,hτ₀,hM⟩ := hnext c ⟨hc.1,hc'.le⟩ hK₀ hC hH hε.1.le hε' hcη hd hδ hθ
    ⟨hlo,hhi⟩ hNc hψ hmon hl hu
  obtain ⟨τ,hτ,hm⟩ := radial_last_sequence_pick hτ₀ hτs
  obtain ⟨M,hdata,hf'⟩ := (hm.and_eventually (hM τ ⟨hτ.1,hτ.2.le⟩)).exists
  obtain ⟨hmass,hnorm,hreg,hgrad,hmoment,hcost,hunit,hi,hbound⟩ := hdata
  refine ⟨bandExponent α c (j+1),⟨(half_pos hϑ.1).trans_le hlo,
    hhi.trans (hϑ.2.le.trans (min_le_right _ _))⟩,?_⟩
  exact hf' hmass hnorm hreg hgrad hmoment hcost hunit hi hbound

end RemovableSingularityLean.StableRemoval
