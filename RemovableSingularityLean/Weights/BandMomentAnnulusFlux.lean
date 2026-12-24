/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulus
public import RemovableSingularityLean.Weights.BandMomentAnnulusLip
public import RemovableSingularityLean.Weights.BandMomentRay
public import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedComparable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two estimates on one physical annulus

§7. The cap and cell
parameters are independent of the annulus. Select the cells first,
and use their radius, rays and trace in both estimates.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux Real
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
open RemovalCriteria FiniteGenus

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U" => ball (0 : E3) 1
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_annulus_flux {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C L₀ N₀ : ℝ, 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/4096 ∧ 2*d*L₀ ≤ 1 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧ 0 < L₀ ∧ 0 ≤ N₀ ∧
    ∃ B : ℝ → ℝ, (∀ σ : ℝ, 0 ≤ B σ) ∧
    ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → stationary F S P₀ → stable F S P₀ →
    ∀ R ∈ Ioc (0:ℝ) 1,
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let S' := {y : E3 | R • y ∈ S} ∩ W
    let G := fun y : E3 => F ((0:E3) + R • y)
    IsOpen W ∧ W ⊆ U ∧ embedded_surface S' ∧ proper_in S' W ∧
    stationary (N := E3) G S' W ∧ stable (N := E3) G S' W ∧
    K ⊆ ball (0:E3) (1/4) ∧ (∀ x ∈ S' ∩ V, closedBall x d ⊆ K) ∧
    (∃ ν : E3 → E3, ContinuousOn ν S' ∧ ∀ x ∈ S', euclideanUnitNormal S' x (ν x)) ∧
    ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T₀ : E3 → ℝ → ℝ),
      FluxTurnSelection S' V K H d k P A T₀ ∧
      let s := fluxRadius S' P d k
      let r := fluxAdjustedRadius G S' P d k
      (∀ x ∈ S' ∩ V, 0 < r x ∧ s x / L₀ ≤ r x ∧ r x ≤ s x * L₀) ∧
      ∀ {χ w : E3 → ℝ}, LocallyLipschitzOn S' χ → LocallyLipschitzOn S' w →
      (∀ x ∈ S', χ x ≠ 0 → 1/32 ≤ ‖x‖ ∧ ‖x‖ ≤ 1/8) →
      (∀ x ∈ closure {y ∈ S' | χ y ≠ 0}, 0 < w x) →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
      (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → ∀ {η : ℝ}, 0 < η → ∀ t : ℝ,
      let f := fun y => χ y * √(w y * bandPsi φ η t (s y))
      let b := fun y => bandMomentSlope φ η t (s y)
      let g := fun y => f y * √(b y)
      let Ω := fluxOmega S' P d k
      let J₀ := fluxTraceSum (fluxContributing S' P V d k) A T₀ (fun y => f y ^ 2 / s y)
      let W₀ := ∫ y in S', fluxOrdinaryEnergy S' f y ∂μ
      let W₁ := ∫ y in S', fluxOrdinaryEnergy S' g y ∂μ
      let m := ∫ y in S', (f y/s y)^2 ∂μ
      let X := fluxSurfaceTest G S' s g
      let Y := fun y => f y ^ 2 * ‖fluxRadiusDefect G S' P d k y‖ ^ 2
      IntegrableOn (fluxOrdinaryEnergy S' χ) S' μ ∧
      LocallyLipschitzOn S' f ∧ LocallyLipschitzOn S' g ∧
      (∀ x ∈ S', f x ≠ 0 → closedBall x (30*d) ⊆ V) ∧
      (∀ x ∈ S', f x ≠ 0 → x ≠ 0) ∧
      (∀ x ∈ closure {y ∈ S' | f y ≠ 0}, 0 < w x) ∧
      (∀ᵐ y ∂(μ).restrict S', f y ≠ 0 →
        DifferentiableWithinAt ℝ (fun z => log (r z)) S' y) ∧
      IntegrableOn Y S' μ ∧ IntegrableOn (fluxOrdinaryEnergy S' f) S' μ ∧
      (∫⁻ y in S', E (b y ^ 2 * Y y) ∂μ) ≤ E (η^2 * (N₀ * W₀)) ∧
      IntegrableOn X Ω μ ∧ FluxWeightedTrace S' s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
      IntegrableOn (fluxOrdinaryEnergy S' g) S' μ ∧
      IntegrableOn (fun y => g y^2 / s y) S' μ ∧ IntegrableOn (fun y => (g y / s y)^2) S' μ ∧
      IntegrableOn (fun y => f y^2 / s y) S' μ ∧ IntegrableOn (fun y => (f y / s y)^2) S' μ ∧
      W₁ ≤ 2*η*W₀ + 2*η^3*m ∧
      ∀ σ : ℝ, 0 < σ →
        svAreaFactor * ((l/2) * (η/2 * J₀.toReal)) ≤
          (∫ y in Ω, X y ∂μ) + B σ * W₁ + |R| * C * (∫ y in S', g y ^ 2 / s y ∂μ) +
          σ * (√W₁ * √(∫ y in S', (g y / s y)^2 ∂μ)) := by
  obtain ⟨L₀,hL,hcomp⟩ := flux_adjusted_comparable hl hb (fun y _ => hh y) hf hell
  have ht : 0 < min (1/4096:ℝ) (1/(2*L₀)) := by positivity
  obtain ⟨H,d,k,C,_,N₀,hH,hd,_,hk,hC,_,hN,B,hB,hcover⟩ :=
    band_moment_flux hl hb hh hf hell (lt_min hr₀ ht)
  obtain ⟨hd',hd₀⟩ := le_min_iff.mp (le_min_iff.mp hd.2).2
  have hd'' : 2*d*L₀ ≤ 1 := by
    linarith only [(le_div_iff₀ (mul_pos zero_lt_two hL)).mp hd₀]
  refine ⟨H,d,k,C,L₀,N₀,hH,⟨hd.1,hd.2.trans (min_le_left _ _)⟩,hd',hd'',hk,hC,hL,hN,B,hB,?_⟩
  intro S hs hp hstat hstable R hR W V K S' G
  obtain ⟨hw,hw',hs',hp',hstat',hstable',ν,hν,hunit⟩ :=
    band_moment_annulus hs hp hstat hstable hR
  obtain ⟨hv,hK,hkw,hL',hlw,hm,hn,hbuf⟩ := band_moment_annulus_margins hd'
  have hscale : ‖(0:E3)‖ + |R|/2 ≤ 1/2 := by
    rw [norm_zero,zero_add,abs_of_pos hR.1]
    linarith only [hR.2]
  have hmargin (x) (hx : x ∈ S' ∩ V) := hm x hx.2
  obtain ⟨P,A,T₀,hsel,_,hflux⟩ := hcover 0 R hscale hs' hp' hw hstat'
    hv hK hkw hL' hlw hmargin (fun p hp => hn p hp.2)
  have hK' : K ⊆ ball (0:E3) (1/4) := hkw.trans inter_subset_right
  have hbound := hcomp 0 R hscale hs' hd.1 hk.1 hK' hsel
  refine ⟨hw,hw',hs',hp',hstat',hstable',hK',hmargin,⟨ν,hν,hunit⟩,P,A,T₀,hsel,hbound,?_⟩
  intro χ w hχ hw₀ hχ' hw₁ φ hφ hmon hlow hhigh hder η hη t f b g Ω J₀ W₀ W₁ m X Y
  have hc : closure {y ∈ S' | χ y ≠ 0} ⊆ {y : E3 | 1/32 ≤ ‖y‖ ∧ ‖y‖ ≤ 1/8} :=
    closure_minimal (fun y hy => hχ' y hy.1 hy.2)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  obtain ⟨hlf,hlg⟩ := band_moment_annulus_lip (t := t) hs' hv hsel hφ hmon hlow hhigh
    hη hχ hw₀ (fun x _ hx =>
      ⟨hbuf x (hc hx).1 (hc hx).2 (mem_closedBall_self (by have := hd.1;positivity)),hw₁ x hx⟩)
  have hnon (x) (hx : f x ≠ 0) : χ x ≠ 0 := left_ne_zero_of_mul hx
  have hmargin' (x) (hx : x ∈ S') (h : f x ≠ 0) : closedBall x (30*d) ⊆ V :=
    hbuf x (hχ' x hx (hnon x h)).1 (hχ' x hx (hnon x h)).2
  have hmargin'' (x) (hx : x ∈ S') (h : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd.1])).trans (hmargin' x hx h)
  have hnormal (x) (hx : x ∈ S' ∩ closedBall (0:E3) (1/2)) :
      ContinuousWithinAt ν S' x ∧ ∀ᶠ y in 𝓝[S'] x, euclideanUnitNormal S' y (ν y) :=
    ⟨hν x hx.1,Filter.Eventually.mono self_mem_nhdsWithin fun y hy => hunit y hy⟩
  have hres := hflux hnormal hlf hmargin' hφ hmon hlow hhigh hη t hlg
  obtain ⟨hdiff,hi,he,hdef,hX,htrace,hfin,heg,hi₁,hi₂,_⟩ := hres 1 one_pos
  obtain ⟨hi₀,hM,_⟩ := flux_real_weights hs' hsel hlf hmargin''
  have hiχ : IntegrableOn (fluxOrdinaryEnergy S' χ) S' μ := by
    have hmχ (x) (hx : x ∈ S') (h : χ x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
      (closedBall_subset_closedBall (by linarith only [hd.1])).trans
        (hbuf x (hχ' x hx h).1 (hχ' x hx h).2)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
    obtain ⟨_,_,_,_,_,_,_,hmeas,hfinite,_⟩ := htest hχ hmχ
    have hn (x) : 0 ≤ fluxOrdinaryEnergy S' χ x := by unfold fluxOrdinaryEnergy; positivity
    have ha : AEMeasurable (fluxOrdinaryEnergy S' χ) ((μ).restrict S') :=
      hmeas.ennreal_toReal.congr (ae_of_all _ fun x => ENNReal.toReal_ofReal (hn x))
    exact ⟨ha.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (ae_of_all ((μ).restrict S') hn)).mpr hfinite⟩
  refine ⟨hiχ,hlf,hlg,hmargin',fun x hx _ => norm_pos_iff.mp
    (lt_trans (by norm_num : (0:ℝ) < 1/64) hx.2.1),?_,hdiff,hi,he,hdef,hX,htrace,hfin,
    heg,hi₁,hi₂,hi₀,hM,?_,?_⟩
  · intro x hx
    have hsub : {y ∈ S' | f y ≠ 0} ⊆ {y ∈ S' | χ y ≠ 0} :=
      fun y hy => ⟨hy.1,hnon y hy.2⟩
    exact hw₁ x (closure_mono hsub hx)
  · exact band_moment_energy hφ hmon hlow hhigh hder hη t hs' hd.1 hk.1 hK'
      hsel hlf hmargin' hlg he heg
  intro σ hσ
  exact (hres σ hσ).2.2.2.2.2.2.2.2.2.2

end RemovableSingularityLean.Weights
