/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusWindow
public import RemovableSingularityLean.Weights.BandMomentAnnulusCost
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Simultaneous annular estimates for the actual cutoff family

§7. Use a single choice of polar
cells and of each weight extension in the count integrals, the
two flux inequalities and the trace. Transfer the latter to the
same radial measure as the recurrence before summing.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux Real
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
open RemovalCriteria FiniteGenus

local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U₀" => ball (0 : E3) 1
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_selected_window {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U₀, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U₀, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C L₀ N₀ K₀ J B₀ : ℝ, 0 < B₀ ∧ 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/4096 ∧ 2*d*L₀ ≤ 1 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧ 0 < L₀ ∧ 0 ≤ N₀ ∧ 0 < K₀ ∧ 0 < J ∧
    ∃ B : ℝ → ℝ, (∀ σ : ℝ, 0 ≤ B σ) ∧
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → stationary F S P₀ → stable F S P₀ →
    ContinuousOn (fun x => joP F (x,gapBaseNormal S x x)) S →
    ∀ {M H' : ℝ} {j : ℕ} {δ : ℕ → ℝ}, 0 < j → 400*j+8 ≤ M → 2 ≤ H' →
    ∀ {W' : E3 → ℝ}, (∀ x ∈ countDomain S M δ j, 0 < W' x) →
    bandRegular E3 S (countDomain S M δ j) W' →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → (∀ x, deriv φ x ≤ 2) → ∀ {η : ℝ}, 0 < η → η ≤ 1 →
    ∀ t θ σ ξ : ℝ, |θ| ≤ 1 → 0 < σ → 0 < ξ →
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let I := countCore S M δ j
    let D := relativeCurvatureRadius S
    let E₁ := {z ∈ I | M/4 ≤ |logRadius z - M|}
    let E₂ := {z ∈ I | D z ≤ H'*bandCutoff (δ j*M)}
    let R := fun n => min 1 (16 * growthRadius n)
    let O := fun n => {y : E3 | R n • y ∈ S} ∩ W
    let G := fun n (y : E3) => F ((0:E3) + R n • y)
    let z := fun n (x : E3) => (R n)⁻¹ • x
    let ψ := bandPsi φ η t
    let Cs := (J^2/l + 3*J)/(l/2)
    ∃ (N : ℕ) (χ : E3 → ℝ) (h w : ℕ → E3 → ℝ) (P : ℕ → Set E3)
      (A : ℕ → E3 → Q → E3 × E3) (T₀ : ℕ → E3 → ℝ → ℝ),
    let u := fun n x => (O n).indicator (h n) (z n x)
    let e := fun n x => (‖x‖/R n) * (O n).indicator
      (fun y => ‖gapBaseGradient (O n) (h n) y‖) (z n x)
    let s := fun n => fluxRadius (O n) (P n) d k
    let r := fun n => fluxAdjustedRadius (G n) (O n) (P n) d k
    let f := fun n y => h n y * √(w n y * ψ (s n y))
    let g := fun n => bandAnnularMomentDensity W' (u n) (s n ∘ z n) φ η t (R n)
    let v := fun n x => (u n x^2 + e n x^2)*W' x*ψ (s n (z n x))
    let p := fun n x => u n x^2*W' x*ψ (s n (z n x))*
      ⟪fluxIntrinsicTensor F S x (bandZ S W' θ x),bandZ S W' θ x⟫
    let Z := fun n y => ‖y‖⁻¹ • bandZ (O n) (w n) θ y
    let T := fun n y => joP (G n) (y,gapBaseNormal (O n) y y)
    let X := fun n y => bandMomentSlope φ η t (s n y) •
      gapBaseGradient (O n) (fun x => log (r n x)) y
    let D₁ := fun n y => bandMomentSlope φ η t (s n y) •
      fluxIntrinsicTensor (G n) (O n) y (gapBaseGradient (O n) (fun x => log (r n x)) y)
    let H₀ := fun n y => (2*√(w n y * ψ (s n y))) • gapBaseGradient (O n) (h n) y +
      (θ*f n y) • (‖y‖⁻¹ • bandR (O n) y)
    let H₁ := fun n y => if f n y = 0 then 0 else T n y (H₀ n y) (H₀ n y)
    let V₁ := fun n y => (f n y/‖y‖)^2 +
      (√(w n y * ψ (s n y)) * ‖gapBaseGradient (O n) (h n) y‖)^2
    let J₀ := fun n => fluxTraceSum (fluxContributing (O n) (P n) V d k) (A n) (T₀ n)
      (fun y => f n y ^ 2 / s n y)
    let m := fun n => ∫ x in I, g n x ∂radialMeasure
    let X₂ := fun n => ∫ y in O n, f n y^2*⟪D₁ n y,X n y⟫ ∂μ
    let ZX := fun n => ∫ y in O n, f n y^2*⟪D₁ n y,Z n y⟫ ∂μ
    let W₀ := fun n => ∫ y in O n, fluxOrdinaryEnergy (O n) (f n) y ∂μ
    let V₂ := fun n => ∫ x in I, v n x ∂radialMeasure
    let Zp := fun n => ∫ x in I, p n x ∂radialMeasure
    ContinuousOn χ I ∧ (∀ x ∈ I, |χ x| ≤ 1) ∧ (∀ x ∈ countInterior S M δ j, χ x = 1) ∧
    (∀ x ∈ I, χ x^2 = ∑ n ∈ Finset.range N, u n x^2) ∧
    (∀ᵐ x ∂radialMeasure.restrict I,
      (∑ n ∈ Finset.range N, e n x^2) ≤ B₁*χ x^2 +
        B₁*(E₁.indicator (fun _ => 1) x + E₂.indicator (fun y => D y^(-2:ℝ)) x)) ∧
    (∀ x ∈ I, ∀ n : ℕ, u n x ≠ 0 ∨ e n x ≠ 0 →
      0 < s n (z n x) ∧ s n (z n x) ≤ B₀*(‖x‖/R n)*D x ∧
      |log (D x) - log (s n (z n x))| ≤ B₀) ∧
    IsOpen W ∧ K ⊆ ball (0:E3) (1/4) ∧
    ∀ n, R n ∈ Ioc (0:ℝ) 1 ∧ embedded_surface (O n) ∧ proper_in (O n) W ∧
      stationary (N := E3) (G n) (O n) W ∧ O n ∩ V ⊆ K ∧
      (∃ ν : E3 → E3, ContinuousOn ν (O n) ∧ ∀ y ∈ O n, euclideanUnitNormal (O n) y (ν y)) ∧
      FluxTurnSelection (O n) V K H d k (P n) (A n) (T₀ n) ∧
      (∀ y ∈ O n ∩ V, 0 < r n y ∧ s n y / L₀ ≤ r n y ∧ r n y ≤ s n y * L₀) ∧
      LocallyLipschitzOn (O n) (h n) ∧ LocallyLipschitzOn (O n) (w n) ∧
      (∀ y ∈ closure {x ∈ O n | h n x ≠ 0}, y ∈ O n ∧ R n • y ∈ I) ∧
      (∀ y ∈ O n, R n • y ∉ I → h n y = 0) ∧ (∀ x ∈ I, u n x ≠ 0 → w n (z n x) = W' x) ∧
      LocallyLipschitzOn (O n) (f n) ∧
      (∀ x ∈ O n, f n x ≠ 0 → closedBall x (30*d) ⊆ V) ∧
      (∀ᵐ y ∂(μ).restrict (O n), f n y ≠ 0 →
        DifferentiableWithinAt ℝ (fun x => log (r n x)) (O n) y) ∧
      IntegrableOn (fluxOrdinaryEnergy (O n) (f n)) (O n) μ ∧
      IntegrableOn (fun y => (f n y/s n y)^2) (O n) μ ∧
      IntegrableOn (g n) I radialMeasure ∧ 0 ≤ m n ∧
      IntegrableOn (v n) I radialMeasure ∧ V₂ n = (∫ y in O n, V₁ n y ∂μ) ∧
      IntegrableOn (p n) I radialMeasure ∧
      Zp n = (∫ y in O n, f n y^2*⟪fluxIntrinsicTensor (G n) (O n) y (Z n y),Z n y⟫ ∂μ) ∧
      ContinuousOn (Z n) {y ∈ O n | f n y ≠ 0} ∧
      IntegrableOn (fun y => f n y^2*⟪D₁ n y,X n y⟫) (O n) μ ∧
      IntegrableOn (fun y => f n y^2*⟪D₁ n y,Z n y⟫) (O n) μ ∧
      IntegrableOn (fun y => f n y^2*⟪fluxIntrinsicTensor (G n) (O n) y (Z n y),Z n y⟫) (O n) μ ∧
      (∫ y in O n, f n y^2 ∂μ) ≤ V₂ n ∧
      IntegrableOn (H₁ n) (O n) μ ∧ (∫ y in O n, H₁ n y ∂μ) ≤ 8*J*V₂ n ∧
      ∃ R₁ U₁ W₁ Z₂ : ℝ,
      ((3/4 * X₂ n + (svAreaFactor*l/4)*η*(J₀ n).toReal ≤ ZX n + R₁ +
        η * ((K₀+2)*N₀*W₀ n + Z₂ + K₀^2*η^2*m n) +
        (B σ + σ/(2*η))*W₁ + σ/2 * η^2*m n ∧
        l/8 * η^2*m n ≤ X₂ n + η^2 * (2*K₀*N₀ + l/4*(40/(k*d))^2) * W₀ n) ∧
        R₁ ≤ 3*(ξ/48)*η^2*m n + 1/(4*(ξ/48))*U₁) ∧
      W₁ ≤ 2*η*W₀ n + 2*η^3*m n ∧
      W₀ n ≤ (1+Cs) * (3*V₂ n + 2*Z₂ + η^2*m n) ∧
      U₁ ≤ (5*K₀^2+C^2)*V₂ n ∧ Z₂ ≤ 1/l*Zp n := by
  obtain ⟨H,d,k,C,L₀,N₀,K₀,J,B₀,hB₀,hH,hd,hd',hd'',hk,hC,hL,hN,hK₀,hJ,B,hB,hwin⟩ :=
    band_moment_annulus_window hl hb hh hf hell hr₀
  obtain ⟨B₁,hB₁,hcut⟩ := band_moment_annulus_cost
  refine ⟨H,d,k,C,L₀,N₀,K₀,J,B₀,hB₀,hH,hd,hd',hd'',hk,hC,hL,hN,hK₀,hJ,B,hB,B₁,hB₁,?_⟩
  intro S hs hp hstat hstable hP M H' j δ hj hM hH' W' hpos hreg φ hφ hmon hlo hhi hder η hη
    hη' t θ σ ξ hθ hσ hξ W V K I D E₁ E₂ R O G z ψ Cs
  obtain ⟨N,χ,h,hχ,hχ',hone,_,hc,hpart,he⟩ := hcut hs hp (δ := δ) hj hM hH'
  have hw (n : ℕ) := hwin hs hp hstat hstable hP (R n) ⟨(hc n).1,(hc n).2.1⟩
  choose hop _hs₀ hs' hp' hstat' _hst hK hball hn P A T₀ hsel hr htest using hw
  have ht (n : ℕ) := htest n hpos hreg (hc n).2.2.2.1 (hc n).2.2.2.2
  choose w hw₀ hcl hz heq hcmp hfield using ht
  refine ⟨N,χ,h,w,P,A,T₀,?_⟩
  intro u e s r f g v p Z T X D₁ H₀ H₁ V₁ J₀ m X₂ ZX W₀ V₂ Zp
  have hIS : I ⊆ S := fun _ hx => (count_core_subset S M δ j hx).1.1
  refine ⟨hχ.continuousOn.mono hIS,fun x hx => ?_,hone,hpart,he,fun x hx n => hcmp n x hx,
    hop 0,hK 0,?_⟩
  · rw [abs_of_nonneg (hχ' x (hIS hx)).1]
    exact (hχ' x (hIS hx)).2
  intro n
  obtain ⟨_,hlf,_,hmargin,_,_,hdiff,_,hiW,_,_,_,_,_,_,_,_,hiM,hW,hrest⟩ :=
    hfield n hφ hmon hlo hhi hder hη hη' t
  obtain ⟨⟨hi₀,hm⟩,⟨hi₁,hv⟩,⟨hi₂,hp₂⟩,hZ,hiX,hiY,hiP,_,hsq,hiH,hH₁,hflux,hstab⟩ :=
    hrest θ σ (ξ/48) hθ hσ (by positivity)
  have hc' : O n ∩ V ⊆ K := fun y hy => hball n y hy (mem_closedBall_self hd.1.le)
  change m n = _ at hm
  change V₂ n = _ at hv
  change Zp n = ∫ y in O n, f n y^2*⟪fluxIntrinsicTensor (G n) (O n) y (Z n y),Z n y⟫ ∂μ at hp₂
  refine ⟨⟨(hc n).1,(hc n).2.1⟩,hs' n,hp' n,hstat' n,hc',hn n,hsel n,hr n,(hc n).2.2.2.1,hw₀ n,hcl n,hz n,heq n,
    hlf,hmargin,hdiff,hiW,hiM,hi₀,?_,hi₁,hv,hi₂,hp₂,hZ,hiX,hiY,hiP,hsq.trans_eq hv.symm,
    hiH,?_,?_⟩
  · rw [hm]
    exact integral_nonneg fun _ => sq_nonneg _
  · rw [hv]
    exact hH₁
  rw [hm,hv,hp₂]
  exact ⟨_,_,_,_,hflux,hW,hstab⟩

end RemovableSingularityLean.Weights
