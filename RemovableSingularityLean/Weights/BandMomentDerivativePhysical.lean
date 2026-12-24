/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDerivativePhysicalArea
public import RemovableSingularityLean.Weights.BandMomentDerivativePhysicalSupport
public import RemovableSingularityLean.Weights.BandMomentDerivativeACL
public import RemovableSingularityLean.Weights.BandMomentSourcePhysical
import RemovableSingularityLean.Weights.BandCurlScaleComponents
import RemovableSingularityLean.Weights.BandMomentAnnulusJets
import RemovableSingularityLean.Weights.BandMomentAnnulus
import RemovableSingularityLean.Weights.BandMomentTerminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The derivative and radial estimates for a physical count

§7. Use the scaled weak equations on the counting
region, the local scalar approximations there and the radius
comparison on the original core. The radius threshold precedes
the constants in the field bounds. The same extended field enters
the volume integral, the endpoint sum and every radial segment.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open MeasureTheory Topology Real
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0:E3) 1

theorem band_moment_derivative_physical {F : E3 → E3 → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ν ≤ F y n)
    (hh : ∀ y z (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      ν * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {B C₀ K₀ : ℝ}, 0 ≤ B →
    ∃ C U₁ V₁ : ℝ, 0 < C ∧ 0 ≤ U₁ ∧ 0 ≤ V₁ ∧
    ∀ {S I I₀ P : Set E3} {R H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {τ : E3 → ℝ → ℝ}
      {N W : E3 → E3} {d₀ E χ f square mass : E3 → ℝ},
    embedded_surface S → proper_in S (U \ {(0:E3)}) → I₀ ⊆ I → R ∈ Ioc (0:ℝ) 1 →
    d ∈ Ioc (0:ℝ) r₀ → d ≤ 1/4096 → 0 < k →
    let O := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let X := fun y : E3 => R • y
    let T := {y : E3 | R • y ∈ S} ∩ O
    let D := {y ∈ T | f y ≠ 0}
    let U₀ := T ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let s := fluxRadius T P d k
    let Y₀ := fun y : E3 => R • W (R • y)
    let Z₀ := fun y => svAreaFactor • fluxIntrinsicTensor J T y (Y₀ y)
    let P₀ := fun y => joP J (y,gapBaseNormal T y y)
    let a := fun y => (R/‖X y‖)^2*square (X y)
    let d' := fun y => R^2*d₀ (X y)
    IsOpen O → embedded_surface T → proper_in T O → stationary (N := E3) J T O →
    FluxTurnSelection T V K H d k P A τ →
    ContinuousOn N T → (∀ y ∈ T, euclideanUnitNormal T y (N y)) →
    LocallyLipschitzOn T f → (∀ y ∈ T, f y ≠ 0 → closedBall y (30*d) ⊆ V) →
    (∀ y ∈ T, f y ≠ 0 → χ y ≠ 0) →
    (∀ y ∈ closure {z ∈ T | χ z ≠ 0}, y ∈ T ∧ X y ∈ I₀) →
    (∀ x ∈ I₀, T.indicator χ (R⁻¹ • x) ≠ 0 →
      s (R⁻¹ • x) ≤ B*(‖x‖/R)*relativeCurvatureRadius S x) →
    (∀ y ∈ U₀, U₀ ∈ 𝓝[T] y) → (∀ y ∈ T, ⟪gapBaseNormal T y y,Y₀ y⟫ = 0) →
    (∀ c ∈ U₀, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ c ∈ O ∧ T ∩ O ⊆ U₀ ∧
      (∀ y ∈ T ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal T y y = m y ∨ gapBaseNormal T y y = -m y)) ∧
      IntegrableOn d' (T ∩ O) μ ∧ IntegrableOn b (T ∩ O) μ ∧
      higherLocalTest T O 1 d' 0 (bandHeightFlux J T Y₀) 0 ∧
      higherLocalTest T O 1 b 0 (bandCurlFlux m Y₀) 0 ∧
      ∀ᵐ y ∂(μ).restrict (T ∩ O), R^2 * E (X y) = |b y|) →
    ContinuousOn Y₀ U₀ → ContinuousOn Z₀ U₀ →
    (∀ y ∈ U₀, let x := X y
      P₀ y (Y₀ y) (Y₀ y) ≤ a y ∧ 0 ≤ a y ∧ 0 ≤ mass x ∧ mass x ≤ 1 ∧
      ∀ r L : ℝ, 0 ≤ r → 0 ≤ L → r ≤ L*(‖x‖/R)*relativeCurvatureRadius S x →
        r * ‖Y₀ y‖ ≤ L*C₀ ∧ r * ‖Z₀ y‖ ≤ svAreaFactor * (K₀*(L*C₀)) ∧
          r^2 * a y ≤ K₀*(L*C₀)^2) →
    (∀ c ∈ U₀, ∀ {u : E3 → ℝ} {Q : E3 → E3 →L[ℝ] ℝ},
      ContDiffAt ℝ 1 Q (X c) → (∀ᶠ z in 𝓝[U₀] c, u z = Q (X z) (W (X z))) →
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ u atTop (U₀ ∩ O) ∧ MemLp G 2 ((μ).restrict (U₀ ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U₀ ∩ O))) atTop (𝓝 0)) →
    let A₁ := fun y => f y^2*a y
    let E₁ := fun y => f y^2*(s y^2*((d' y)^2+(R^2 * E (X y))^2))
    let W₁ := fluxOrdinaryEnergy T f
    ∀ {q u : E3 → ℝ} {K₁ C₁ J₁ L₁ L₂ : ℝ},
    0 ≤ K₁ → 0 ≤ C₁ → 0 ≤ J₁ → I ⊆ S →
    (∀ x ∈ I, 0 < ‖x‖ ∧ 0 < relativeCurvatureRadius S x) →
    Measurable E → Measurable square → Measurable mass → Measurable u →
    ContinuousOn q S → (∀ x ∈ S, -C₁ ≤ q x ∧ q x ≤ C₁*(1+gapBaseCurvature S x^2)) →
    (∀ x ∈ I, 0 ≤ u x ∧ u x ≤ K₁/(relativeCurvatureRadius S x)^2) →
    (∀ y ∈ T, (∀ v, 0 ≤ P₀ y v v ∧ P₀ y v v ≤ J₁*‖v‖^2) ∧
      ∀ v w, P₀ y v w = P₀ y w v) →
    MeasurableSet U₀ → (∀ A ⊆ I, IsCompact A → IntegrableOn d₀ A μ) →
    (∀ᵐ x ∂(μ).restrict I₀,
      |‖x‖^2*d₀ x-square x-mass x*(‖x‖^2*q x)-u x| ≤ L₁/(relativeCurvatureRadius S x)^2 ∧
      |‖x‖^2*E x| ≤ L₂/(relativeCurvatureRadius S x)^2) →
    (∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ U₀) → HasCompactSupport (U₀.domRestrict ψ) →
      let v := fun y => ψ y * d' y
      let g := fun y => ⟪fluxIntrinsicTensor J T y (Y₀ y),gapBaseGradient T ψ y⟫
      IntegrableOn v U₀ μ ∧ IntegrableOn g U₀ μ ∧ (∫ y in U₀, v y ∂μ) = (∫ y in U₀, g y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict U₀, DifferentiableWithinAt ℝ ψ T y) →
    IntegrableOn (fun y => (f y/s y)^2) T μ → IntegrableOn W₁ T μ →
    let Q := fun y => mass (X y)*(R^2*q (X y))
    let U₂ := fun y => (R/‖X y‖)^2*u (X y)
    let w := fun y => R^2*E (X y)
    let r := fun y => d' y - a y - Q y - U₂ y
    let H₁ := fun y => f y^2*(C₁+|r y|)
    let L := fun y => f y^2*(|r y|+s y^2*|r y|^2)
    let L' := fun y => f y^2*(|w y|+s y^2*|w y|^2)
    IntegrableOn A₁ T μ ∧ IntegrableOn L T μ ∧ IntegrableOn L' T μ ∧
    (∀ y ∈ T, f y ≠ 0 → -C₁ ≤ Q y ∧ 0 ≤ U₂ y) ∧
    IntegrableOn H₁ T μ ∧ (∫ y in T, H₁ y ∂μ) ≤ C₁ * (∫ y in T, W₁ y ∂μ) + ∫ y in T, L y ∂μ ∧
    (∫ y in T, H₁ y ∂μ) ≤ C₁ * (∫ y in T, f y^2 ∂μ) + ∫ y in T, L y ∂μ ∧
    (∫ y in T, E₁ y ∂μ) ≤ 4*((K₀*(B*C₀)^2)*(∫ y in T, A₁ y ∂μ) +
      (2*B^2*C₁)*C₁*(∫ y in T, W₁ y ∂μ) +
      B^2*K₁*(J₁*(∫ y in T, W₁ y ∂μ) + ∫ y in T, H₁ y ∂μ) + ∫ y in T, L y ∂μ) +
      ∫ y in T, L' y ∂μ ∧
    ∃ (Y : E3 → E3) (D₁ : E3 → ℝ), EqOn Y Y₀ (closure D) ∧
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor J T y (Y y)
    let G := fun y => f y^2*(‖Z y‖^2+s y^2*D₁ y^2)
    (∀ y ∈ D, ⟪gapBaseNormal T y y,Y y⟫ = 0 ∧ P₀ y (Y y) (Y y) ≤ a y ∧
      s y * ‖Z y‖ ≤ svAreaFactor * (K₀*(B*C₀))) ∧
    IntegrableOn G T μ ∧ (∫ y in T, G y ∂μ) ≤
      C*(∫ y in T, E₁ y ∂μ) + U₁*(∫ y in T, A₁ y ∂μ) + V₁*(∫ y in T, W₁ y ∂μ) ∧
    (∀ j : E3 → ℝ, fluxTraceSum (fluxContributing T P V d k) A τ
        (fun y => f y^2 * ‖Z y‖ * j y) =
      fluxTraceSum (fluxContributing T P V d k) A τ
        (fun y => f y^2 * ‖Z₀ y‖ * j y)) ∧
    ∀ p ∈ fluxContributing T P V d k, let l := k * cappedRadius T d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      let u := fun t => ‖Z (A p (t,θ)).1‖
      AbsolutelyContinuousOnInterval u l (τ p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (τ p θ) → |deriv u t| ≤ D₁ (A p (t,θ)).1 := by
  obtain ⟨r₀,G₀,hr₀,hG₀,hgauss⟩ := band_moment_terminal hν hb (fun y _ => hh y) hf hell
  obtain ⟨J₀,hJ₀,hjets⟩ := band_moment_annulus_jets hb (fun y _ => hh y) hf hell
  refine ⟨r₀,hr₀,?_⟩
  intro B C₀ K₀ hB
  obtain ⟨C,U₁,V₁,hC,hU₁,hV₁,hacl⟩ := band_moment_derivative_acl hν hJ₀ (B*C₀)
  refine ⟨C,U₁,V₁,hC,hU₁,hV₁,?_⟩
  intro S I I₀ P R H d k A τ N W d₀ E χ f square mass hs hp hI hR hd hd' hk
    O V K X T D U₀ J s Y₀ Z₀ P₀ a d' ho ht hp' hstat hsel hc hn hl hbuf hχ hcore hcmp
    hopen htan hw hY hZ hsize hloc A₁ E₁ W₁
  obtain ⟨ht',hm⟩ := band_moment_derivative_physical_area hs hp hR
  obtain ⟨hv,_,hk',_⟩ := band_moment_annulus_margins hd'
  obtain ⟨hl',hsupp,hcomp,hv',hi,hsc,hr⟩ :=
    band_moment_derivative_physical_support ht hv hd.1 hR.1 hsel hl hbuf hχ hcore hcmp
  have hsub : closure D ⊆ U₀ := fun _ h => ⟨(hi h).1,hI (hi h).2⟩
  have hact : D ⊆ U₀ := subset_closure.trans hsub
  have hbounds (y) (hy : y ∈ D) := (hsize y (hact hy)).2.2.2.2 (s y) B (hr y hy).1.le hB
    (hr y hy).2
  intro q u K₁ C₁ J₁ L₁ L₂ hK₁ hC₁ hJ₁ hIS hx hE ha hmass hmeas hq hq' hu'
    hP hmD hid hres htest hiW₀ hiW Q U₂ w r H₁ L L'
  have hXi : X '' closure D ⊆ I := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hsub hy).2
  have hX : Continuous X := continuous_id.const_smul R
  obtain ⟨hiA,hiL,hiL',_,hqu,hiH,hHW,_,hHF,_,hiE,hest⟩ :=
    band_moment_source_physical (F := F) (R := R) (Y := Y₀) (d := d₀)
      (M := K₀*(B*C₀)^2) (s := s) (f := f) hs hR ⟨hd.1,hd'⟩ hB hK₁ hC₁ hJ₁ hI hIS
      hx hE ha hmass hmeas hq ht hp' hmD hl hbuf hi hsc (fun y hy h => hr y ⟨hy,h⟩)
      hu' hq' (by
        intro y hy
        obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hsize y hy
        exact ⟨(hP y hy.1).1,fun v => (hP y hy.1).2 v _,h₁,h₂,⟨h₃,h₄⟩,
          fun h => (hbounds y ⟨hy.1,h⟩).2.2⟩)
      (hid _ hXi (hcomp.image hX)) hres htest hiW₀ hiW
  refine ⟨hiA,hiL,hiL',hqu,hiH,hHW,hHF,hest,?_⟩
  have hscale : ‖(0:E3)‖ + |R| / 2 ≤ 1/2 := by
    rw [norm_zero,zero_add,abs_of_pos hR.1]
    linarith only [hR.2]
  have hK := hk'.trans inter_subset_right
  obtain ⟨hd₀,hsmall,hGauss,_⟩ := hgauss 0 R hscale ht hp' ho hstat hd hk hK hsel hc hn
  obtain ⟨_,_,hf',hell',hjet⟩ := hjets R hR
  have hu (y) (hy : y ∈ T) : y ∈ U :=
    mem_ball_zero_iff.mpr (hy.2.2.trans (by norm_num))
  have hreg (y) (hy : y ∈ S) (n : E3) (hn' : ‖n‖ = 1) :=
    hf y (hp.1 hy).1 n (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
  have hlocal := band_curl_scale_components (I := I) (W := W) hs hR.1 ht hh hreg
  obtain ⟨Y,D₁,heq,hiG,hle,htr,hray⟩ := hacl (a := a) (d' := d')
    (E := fun y => R^2 * E (X y)) (Y₀ := Y₀) (F := J)
    ht ho hp' ht' hm hsel hd.1 hd₀ hk hK hG₀ hsmall hGauss hc hn
    (fun y _ => hh ((0:E3) + R • y))
    (fun y hy n hn' => hf' y (hu y hy) n (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero)))
    hl' hsupp (fun y hy n hn' =>
      ⟨hell' y (hu y hy.1) n hn',hjet y hy.1.2 n hn'⟩) htan
    (fun y hy => ⟨(hsize y (hact hy)).1,(hbounds y hy).1⟩) (subset_closure.trans hv')
    hcomp hsub inter_subset_left hopen hw hsc hY hZ
    (fun c h => hlocal c h (hloc c h)) hiA hiE hiW
  refine ⟨Y,D₁,heq,?_,hiG,hle,htr,hray⟩
  intro y hy
  simp only [heq (subset_closure hy)]
  exact ⟨htan y hy.1,(hsize y (hact hy)).1,(hbounds y hy).2.1⟩

end RemovableSingularityLean.Weights
