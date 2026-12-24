/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusData
public import RemovableSingularityLean.Weights.BandMomentAnnulusDrift
import RemovableSingularityLean.LocalGeometry.JOEstimates
public import RemovableSingularityLean.Weights.BandMomentAnnulusWeight
public import RemovableSingularityLean.Weights.BandMomentAnnulusRadius
public import RemovableSingularityLean.Weights.BandMomentAnnulusFlux
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
public import RemovableSingularityLean.Weights.BandMomentAnnulusJets
public import RemovableSingularityLean.Weights.BandMomentStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two flux estimates and stability with one annular selection

§7. All coefficients precede the
annulus. Use the same rays, radius, adjusted radius and trace
for the flux terms and the ordinary energies. Return the three
integrals to radial area with the physical weight.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux Real
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
open RemovalCriteria FiniteGenus

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U₀" => ball (0 : E3) 1
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_annulus_window {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U₀, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C L₀ N₀ K₀ J B₀ : ℝ, 0 < B₀ ∧ 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/4096 ∧ 2*d*L₀ ≤ 1 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧ 0 < L₀ ∧ 0 ≤ N₀ ∧ 0 < K₀ ∧ 0 < J ∧
    ∃ B : ℝ → ℝ, (∀ σ : ℝ, 0 ≤ B σ) ∧
    ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → stationary F S P₀ → stable F S P₀ →
    ContinuousOn (fun x => joP F (x,gapBaseNormal S x x)) S →
    ∀ R ∈ Ioc (0:ℝ) 1,
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let S' := {y : E3 | R • y ∈ S} ∩ W
    let G := fun y : E3 => F ((0:E3) + R • y)
    IsOpen W ∧ W ⊆ U₀ ∧ embedded_surface S' ∧ proper_in S' W ∧
    stationary (N := E3) G S' W ∧ stable (N := E3) G S' W ∧
    K ⊆ ball (0:E3) (1/4) ∧ (∀ x ∈ S' ∩ V, closedBall x d ⊆ K) ∧
    (∃ ν : E3 → E3, ContinuousOn ν S' ∧ ∀ x ∈ S', euclideanUnitNormal S' x (ν x)) ∧
    ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T₀ : E3 → ℝ → ℝ),
      FluxTurnSelection S' V K H d k P A T₀ ∧
      let s := fluxRadius S' P d k
      let r := fluxAdjustedRadius G S' P d k
      (∀ x ∈ S' ∩ V, 0 < r x ∧ s x / L₀ ≤ r x ∧ r x ≤ s x * L₀) ∧
      ∀ {χ W₀' : E3 → ℝ} {M : ℝ} {δ : ℕ → ℝ} {j : ℕ},
      let I := countCore S M δ j
      let z := fun x : E3 => R⁻¹ • x
      let u := fun x => S'.indicator χ (z x)
      let E₀ := fun x => (‖x‖/R) * S'.indicator (fun y => ‖gapBaseGradient S' χ y‖) (z x)
      (∀ x ∈ countDomain S M δ j, 0 < W₀' x) → bandRegular E3 S (countDomain S M δ j) W₀' →
      LocallyLipschitzOn S' χ →
      (∀ y ∈ S', (R • y ∉ I ∨ ‖y‖ < 1/32 ∨ 1/8 < ‖y‖) → χ =ᶠ[𝓝[S'] y] fun _ => 0) →
      ∃ w : E3 → ℝ, LocallyLipschitzOn S' w ∧
      (∀ y ∈ closure {z ∈ S' | χ z ≠ 0}, y ∈ S' ∧ R • y ∈ I) ∧
      (∀ y ∈ S', R • y ∉ I → χ y = 0) ∧ (∀ x ∈ I, u x ≠ 0 → w (z x) = W₀' x) ∧
      (∀ x ∈ I, u x ≠ 0 ∨ E₀ x ≠ 0 → let D := relativeCurvatureRadius S x
        0 < s (z x) ∧ s (z x) ≤ B₀*(‖x‖/R)*D ∧ |log D - log (s (z x))| ≤ B₀) ∧
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
      (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ t : ℝ,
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
      ∀ θ σ κ : ℝ, |θ| ≤ 1 → 0 < σ → 0 < κ →
      let e := fluxDirection S' s
      let q := fun y => χ y^2 * w y
      let Z := fun y => ‖y‖⁻¹ • bandZ S' w θ y
      let r₁ := fun y => 2*χ y*w y*⟪gapBaseGradient S' χ y,e y⟫ +
        θ*q y*⟪‖y‖⁻¹ • bandR S' y,e y⟫
      let a := fun y => fluxRadialA G S' y (e y)
      let D := fun y => gapBaseGradient S' (fun z => log (r z)) y
      let D₀ := fun y => b y • D y
      let D₁ := fun y => b y • fluxIntrinsicTensor G S' y (D y)
      let X₀ := fun y => f y^2 * ⟪D₁ y,D₀ y⟫
      let Y₀ := fun y => f y^2 * ⟪D₁ y,Z y⟫
      let Z₀ := fun y => f y^2 * ‖Z y‖^2
      let Zp := fun y => f y^2 * ⟪fluxIntrinsicTensor G S' y (Z y),Z y⟫
      let C₀ := fun y => if f y = 0 then 0 else
        r₁ y * bandPsi φ η t (s y) * b y * a y / s y
      let L := fun y => (K₀ * (2*√(w y * bandPsi φ η t (s y))*‖gapBaseGradient S' χ y‖))^2 +
        (K₀ * (|θ*f y| * ‖y‖⁻¹))^2 + (|R| * |C*f y|)^2
      let V₁ := fun y => (f y/‖y‖)^2 + (√(w y * bandPsi φ η t (s y)) * ‖gapBaseGradient S' χ y‖)^2
      let T := fun y => joP G (y,gapBaseNormal S' y y)
      let H₀ := fun y => (2*√(w y * bandPsi φ η t (s y))) • gapBaseGradient S' χ y +
        (θ*f y) • (‖y‖⁻¹ • bandR S' y)
      let H₁ := fun y => if f y = 0 then 0 else T y (H₀ y) (H₀ y)
      let X₂ := ∫ y in S', X₀ y ∂μ
      let ZX := ∫ y in S', Y₀ y ∂μ
      let Z₂ := ∫ y in S', Z₀ y ∂μ
      let R₁ := (∫ y in Ω, C₀ y ∂μ) + |R| * C * (∫ y in S', g y^2 / s y ∂μ)
      let Cs := (J^2/l + 3*J)/(l/2)
      let ψ := bandPsi φ η t
      let v₀ := bandAnnularMomentDensity W₀' u (s ∘ z) φ η t R
      let v₁ := fun x => (u x^2 + E₀ x^2)*W₀' x*ψ (s (z x))
      let v₂ := fun x => u x^2*W₀' x*ψ (s (z x))*
        ⟪fluxIntrinsicTensor F S x (bandZ S W₀' θ x),bandZ S W₀' θ x⟫
      (IntegrableOn v₀ I radialMeasure ∧ (∫ x in I, v₀ x ∂radialMeasure) = m) ∧
      (IntegrableOn v₁ I radialMeasure ∧ (∫ x in I, v₁ x ∂radialMeasure) = ∫ y in S', V₁ y ∂μ) ∧
      (IntegrableOn v₂ I radialMeasure ∧ (∫ x in I, v₂ x ∂radialMeasure) = ∫ y in S', Zp y ∂μ) ∧
      ContinuousOn Z {y ∈ S' | f y ≠ 0} ∧
      IntegrableOn X₀ S' μ ∧ IntegrableOn Y₀ S' μ ∧ IntegrableOn Zp S' μ ∧
      IntegrableOn V₁ S' μ ∧ (∫ y in S', f y^2 ∂μ) ≤ (∫ y in S', V₁ y ∂μ) ∧
      IntegrableOn H₁ S' μ ∧ (∫ y in S', H₁ y ∂μ) ≤ 8*J*(∫ y in S', V₁ y ∂μ) ∧
      ((3/4 * X₂ + (svAreaFactor*l/4)*η*J₀.toReal ≤ ZX + R₁ +
        η * ((K₀+2)*N₀*W₀ + Z₂ + K₀^2*η^2*m) +
        (B σ + σ/(2*η))*W₁ + σ/2 * η^2*m ∧
        l/8 * η^2*m ≤ X₂ + η^2 * (2*K₀*N₀ + l/4*(40/(k*d))^2) * W₀) ∧
        R₁ ≤ 3*κ*η^2*m + 1/(4*κ)*(∫ y in S', L y ∂μ)) ∧
      W₀ ≤ (1+Cs) * (3*(∫ y in S', V₁ y ∂μ) + 2*Z₂ + η^2*m) ∧
      (∫ y in S', L y ∂μ) ≤ (5*K₀^2+C^2)*(∫ y in S', V₁ y ∂μ) ∧
      Z₂ ≤ 1/l*(∫ y in S', Zp y ∂μ) := by
  obtain ⟨H,d,k,C,L₀,N₀,hH,hd,hd',hd'',hk,hC,hL,hN,B,hB,hflux⟩ :=
    band_moment_annulus_flux hl hb hh hf hell hr₀
  obtain ⟨K₀,hK₀,hwin⟩ := band_moment_window hl hb hh hf hell
  obtain ⟨J,hJ,hjets⟩ := band_moment_annulus_jets hb (fun y _ => hh y) hf hell
  obtain ⟨B₀,hB₀,hcmp⟩ := band_moment_annulus_radius (d := d) ⟨hd.1,hd'⟩ hk.1
  obtain ⟨hv,_,_,_,_,_,_,hbuf⟩ := band_moment_annulus_margins hd'
  refine ⟨H,d,k,C,L₀,N₀,K₀,J,B₀,hB₀,hH,hd,hd',hd'',hk,hC,hL,hN,hK₀,hJ,B,hB,?_⟩
  intro S hs hp hstat hstable hP R hR W V K S' G
  obtain ⟨hw,hw',hs',hp',hstat',hstable',hK,hm,hn,P,A,T₀,hsel,hbound,htest⟩ :=
    hflux hs hp hstat hstable R hR
  refine ⟨hw,hw',hs',hp',hstat',hstable',hK,hm,hn,P,A,T₀,hsel,hbound,?_⟩
  let s := fluxRadius S' P d k
  intro χ W₀' M δ j I z u E₀ hpos' hreg hχ hzero
  let A₀ := closure {y ∈ S' | χ y ≠ 0}
  obtain ⟨ha,ha',hcore,w,hw₀,hw₁,hval,hgerm⟩ :=
    band_moment_annulus_weight hs hpos' hreg hp' hχ hzero
  have hb' (y) (hy : y ∈ S') (h : χ y ≠ 0 ∨ gapBaseGradient S' χ y ≠ 0) :=
    (hcore y (hval y hy h).1).2
  have hχ' (y) (hy : y ∈ S') (h : χ y ≠ 0) := hb' y hy (Or.inl h)
  have hz (y) (hy : y ∈ S') (h : R • y ∉ I) : χ y = 0 ∧ gapBaseGradient S' χ y = 0 := by
    have hn (ht : χ y ≠ 0 ∨ gapBaseGradient S' χ y ≠ 0) :=
      h (hcore y (hval y hy ht).1).1
    exact ⟨Classical.byContradiction fun ht => hn (.inl ht),
      Classical.byContradiction fun ht => hn (.inr ht)⟩
  have hwz (x) (hx : z x ∈ S') (h : χ (z x) ≠ 0 ∨ gapBaseGradient S' χ (z x) ≠ 0) :
      w (z x) = W₀' x :=
    (hval _ hx h).2.trans (congrArg W₀' (smul_inv_smul₀ hR.1.ne' x))
  have hu (x) (h : u x ≠ 0) : z x ∈ S' ∧ χ (z x) ≠ 0 := by
    have hx : z x ∈ S' := Classical.byContradiction fun ht => h (indicator_of_notMem ht _)
    exact ⟨hx,by rwa [show χ (z x) = u x from (indicator_of_mem hx χ).symm]⟩
  refine ⟨w,hw₀,fun y h => ⟨ha' h,(hcore y h).1⟩,fun y hy h => (hz y hy h).1,
    fun x _ h => hwz _ (hu x h).1 (.inl (hu x h).2),
    fun x _ => hcmp hs hR hsel hb' x,?_⟩
  intro φ hφ hmon hlow hhigh hder η hη hη' t f b g Ω J₀ W₀ W₁ m X Y
  obtain ⟨hiχ,hlf,hlg,hmargin,hneq,hpos,hdiff,hi,he,hdef,hX,htrace,hfin,
    heg,hi₁,hi₂,hi₀,hM,henergy,hbound'⟩ :=
    htest hχ hw₀ hχ' hw₁ hφ hmon hlow hhigh hder hη t
  refine ⟨hiχ,hlf,hlg,hmargin,hneq,hpos,hdiff,hi,he,hdef,hX,htrace,hfin,
    heg,hi₁,hi₂,hi₀,hM,henergy,?_⟩
  intro θ σ κ hθ hσ hκ e q Z r₁ a D D₀ D₁ X₀ Y₀ Z₀ Zp C₀ L V₁ T H₀ H₁ X₂ ZX Z₂ R₁ Cs
    ψ v₀ v₁ v₂
  have hscale : ‖(0:E3)‖ + |R|/2 ≤ 1/2 := by
    rw [norm_zero,zero_add,abs_of_pos hR.1]
    linarith only [hR.2]
  obtain ⟨hb₁,hh',hf',hell',hjet⟩ := hjets R hR
  obtain ⟨hsc,hs₀⟩ := band_moment_annulus_continuous hs' hv hsel
  have hsub : A₀ ⊆ S' ∩ V := fun y hy =>
    ⟨ha' hy,hbuf y (hcore y hy).2.1 (hcore y hy).2.2 (mem_closedBall_self
      (by have := hd.1; positivity))⟩
  obtain ⟨heq,hZ,hiC,hiX,hiY,hiZ,hiL,hiV,hiP⟩ :=
    band_moment_annulus_data hl hh hs hP hpos' hreg hR.1 hd.1 hk.1 hK
      hφ hmon hlow hhigh ⟨hη,hη'⟩ t θ C K₀ hf' hell' hs' hsel ha ha'
      (fun y h => (hcore y h).1) hχ hw₀ (fun y h h' => (hval y h h').1) hgerm
      (fun y h h' => hbuf y (hχ' y h h').1 (hχ' y h h').2)
      (hsc.mono hsub) (fun y h => hs₀ y (hsub h)) hiχ hlf hlg hi he hM
  have harea := band_moment_radial_area (V := S') (χ := χ) (W := W₀') (w := w) (θ := θ) (η := η)
    (t := t) (S := S) (s := s) F G φ hR.1 (count_core_measurable hs hp M δ j)
    (measurableSet_gap_surface hs') (fun _ hx => hx.1.2.1)
    (fun x h => hpos' x (count_core_subset S M δ j h)) (fun _ => ENNReal.toReal_nonneg)
    hz (fun x _ => hwz x) (by
      intro x _ h q'
      obtain ⟨hsx,hne⟩ := hu x h
      obtain ⟨hv',ht⟩ := heq _ hsx hne
      have hx : R • z x = x := smul_inv_smul₀ hR.1.ne' _
      rw [hx] at hv' ht
      change ⟪fluxIntrinsicTensor G S' (z x) (bandZ S' w θ (z x)),bandZ S' w θ (z x)⟫ = _
      rw [hv',ht]) hM hiV hiP
  let E₁ := {y ∈ S' | f y ≠ 0}
  have hE (y) (h : y ∈ E₁) : y ∈ S' ∩ V :=
    hsub (hval y h.1 (Or.inl (left_ne_zero_of_mul h.2))).1
  have ht : ContinuousOn T E₁ := by
    refine (hP.comp (continuous_id.const_smul R).continuousOn
      (show MapsTo (fun y => R • y) E₁ S from fun _ h => h.1.1)).congr ?_
    intro y h
    apply ContinuousLinearMap.ext
    intro v
    apply (InnerProductSpace.toDual ℝ E3).symm.injective
    exact congrFun (heq y h.1 (left_ne_zero_of_mul h.2)).2 v
  have ht' (y) (h : y ∈ E₁) (v) : |T y v v| ≤ J * ‖v‖ * ‖v‖ := by
    have hu := norm_gapBaseNormal hs' h.1
    exact joP_bound (hf' _ (hw' h.1.2) _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)))
      (hjet y h.1.2 _ hu).1 v v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcut⟩ := id hsel
  obtain ⟨_,_,hlip,hcomp,_⟩ := hcut hχ (fun y h hh₀ =>
    (closedBall_subset_closedBall (by linarith only [hd.1])).trans
      (hbuf y (hχ' y h hh₀).1 (hχ' y h hh₀).2))
  obtain ⟨hiH,hH'⟩ := band_moment_annulus_drift
    (a := fun y => √(w y * bandPsi φ η t (s y))) hs' hlip hcomp hlf.continuousOn
    hneq T hJ.le hθ
    (((hw₀.continuousOn.mono (show E₁ ⊆ S' from fun _ h => h.1)).mul
      ((band_psi_smooth hφ η t).continuousOn.comp (hsc.mono (fun _ h => hE _ h))
        (fun y h => hs₀ y (hE y h)))).sqrt) ht ht' hiV
  refine ⟨harea.1,harea.2.1,harea.2.2,hZ,hiX,hiY,hiP,hiV,?_,hiH,hH',?_,?_⟩
  · have hle : ∀ᵐ y ∂(μ).restrict S', f y^2 ≤ V₁ y := by
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs')] with y hy
      have hpos' : 0 < ‖y‖ := lt_trans (by norm_num : (0:ℝ) < 1/64) hy.2.1
      have hsmall : ‖y‖ ≤ 1 := hy.2.2.le.trans (by norm_num)
      refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
      rw [div_pow]
      exact le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ (norm_nonneg _) hsmall)
    have hme : AEMeasurable (fun y => f y^2) ((μ).restrict S') :=
      (hlf.continuousOn.aemeasurable (measurableSet_gap_surface hs')).pow_const (2:ℕ)
    apply integral_mono_ae _ hiV hle
    refine hiV.mono' hme.aestronglyMeasurable ?_
    exact hle.mono fun y hy => by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  · exact hwin 0 R hscale hφ hmon hlow hhigh hder hη hη' hs' hN hd.1 hk.1 hK hm hsel
      t θ χ w hχ hw₀ hlf hlg hmargin hneq he hdef hX hi₂ (B σ) C σ κ hσ hκ (hbound' σ hσ)
      hiC hiX hiY hiZ hiL
  obtain ⟨ν,hν,hunit⟩ := hn
  have hor (O : Set E3) (_ : IsOpen O) (_ : IsCompact (closure O)) (_ : closure O ⊆ W) :
      ∃ n : E3 → E3, ContinuousOn n (S' ∩ O) ∧ ∀ y ∈ S' ∩ O, euclideanUnitNormal S' y (n y) :=
    ⟨ν,hν.mono inter_subset_left,fun y hy => hunit y hy.1⟩
  exact band_moment_stability (F := G) (U := W) (τ := R) hl hb₁ hh' hf' hell'
    hJ.le hjet hs' inter_subset_right hw hw' hstat' hstable' hor hφ hmon hlow hhigh hη hθ
    (by rw [abs_of_pos hR.1];exact hR.2) hd.1 hk.1 hK hsel hχ hw₀ t K₀ C
    hlf hmargin hpos he hiV hiZ hiL hiP

end RemovableSingularityLean.Weights
