/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDerivativeAnnulus
public import RemovableSingularityLean.Weights.BandCurlScaleExtension
public import RemovableSingularityLean.Weights.BandCurlScaleACL
public import RemovableSingularityLean.IntrinsicFlux.FluxJumpTrace
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape

/-!
# One cutoff for the annular estimate and the radial segments

§7. A segment can leave the counting domain. Retain the
extended field along the whole segment and recover the original field
on the support of the test.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open MeasureTheory Topology InnerProductSpace Real
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_derivative_acl {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (B : ℝ) :
    ∃ C U V₀ : ℝ, 0 < C ∧ 0 ≤ U ∧ 0 ≤ V₀ ∧
    ∀ {S V W O P U₀ : Set E3} {H d k G₀ : ℝ} {F : E3 → E3 → ℝ}
      {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
      {N Y₀ : E3 → E3} {d' E f a : E3 → ℝ},
    embedded_surface S → IsOpen O → proper_in S O →
    S ⊆ closedBall (0:E3) 1 → μ S < ⊤ →
    FluxTurnSelection S V W H d k P A T →
    0 < d → d ≤ 1/8 → 0 < k → W ⊆ ball (0:E3) (1/4) →
    0 ≤ G₀ → G₀*(2*d)^2 ≤ 1/8 →
    (∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G₀) →
    ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
    (∀ x ∈ S, ∀ z (c : ℝ), F x (c • z) = |c| * F x z) →
    (∀ x ∈ S, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    (∃ K, LipschitzOnWith K f S) → HasCompactSupport (S.domRestrict f) →
    let D := {x ∈ S | f x ≠ 0}
    let s := fluxRadius S P d k
    (∀ x ∈ D, ∀ n : E3, ‖n‖ = 1 →
      (∀ w : E3, ⟪n,w⟫ = 0 → ν * ‖w‖^2 ≤ joP F (x,n) w w) ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ K) →
    (∀ x ∈ S, ⟪gapBaseNormal S x x,Y₀ x⟫ = 0) →
    (∀ x ∈ D, joP F (x,gapBaseNormal S x x) (Y₀ x) (Y₀ x) ≤ a x ∧ s x * ‖Y₀ x‖ ≤ B) →
    D ⊆ S ∩ V → IsCompact (closure D) → closure D ⊆ U₀ →
    U₀ ⊆ S → (∀ x ∈ U₀, U₀ ∈ 𝓝[S] x) →
    (∀ x ∈ U₀, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ x ∈ O ∧ S ∩ O ⊆ U₀ ∧
      (∀ y ∈ S ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal S y y = m y ∨ gapBaseNormal S y y = -m y)) ∧
      IntegrableOn d' (S ∩ O) μ ∧ IntegrableOn b (S ∩ O) μ ∧
      higherLocalTest S O 1 d' 0 (bandHeightFlux F S Y₀) 0 ∧
      higherLocalTest S O 1 b 0 (bandCurlFlux m Y₀) 0 ∧
      ∀ᵐ y ∂(μ).restrict (S ∩ O), E y = |b y|) →
    let Z₀ := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y₀ x)
    ContinuousOn s (closure D) → ContinuousOn Y₀ U₀ → ContinuousOn Z₀ U₀ →
    (∀ c ∈ U₀, ∀ B : E3 → E3, B = Y₀ ∨ B = Z₀ → ∀ v : E3,
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ (fun z => ⟪B z,v⟫) atTop (U₀ ∩ O) ∧
          MemLp G 2 ((μ).restrict (U₀ ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U₀ ∩ O))) atTop (𝓝 0)) →
    let A₁ := fun x => f x^2*a x
    let E₁ := fun x => f x^2*(s x^2*((d' x)^2+(E x)^2))
    let W₁ := fluxOrdinaryEnergy S f
    IntegrableOn A₁ S μ → IntegrableOn E₁ S μ → IntegrableOn W₁ S μ →
    ∃ (Y : E3 → E3) (D₁ : E3 → ℝ), EqOn Y Y₀ (closure D) ∧
    let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
    let G := fun x => f x^2*(‖Z x‖^2+s x^2*D₁ x^2)
    IntegrableOn G S μ ∧ (∫ x in S, G x ∂μ) ≤
      C*(∫ x in S, E₁ x ∂μ) + U*(∫ x in S, A₁ x ∂μ) + V₀*(∫ x in S, W₁ x ∂μ) ∧
    (∀ j : E3 → ℝ, fluxTraceSum (fluxContributing S P V d k) A T
        (fun x => f x^2 * ‖Z x‖ * j x) =
      fluxTraceSum (fluxContributing S P V d k) A T
        (fun x => f x^2 * ‖Z₀ x‖ * j x)) ∧
    ∀ p ∈ fluxContributing S P V d k, let l := k * cappedRadius S d p / 20
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π →
      let y := fun t => ‖Z (A p (t,θ)).1‖
      AbsolutelyContinuousOnInterval y l (T p θ) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo l (T p θ) → |deriv y t| ≤ D₁ (A p (t,θ)).1 := by
  obtain ⟨C,U,V₀,hC,hU,hV,hann⟩ := band_moment_derivative_annulus hν hK B
  refine ⟨C,U,V₀,hC,hU,hV,?_⟩
  intro S V W O P U₀ H d k G₀ F A T N Y₀ d' E f a hs ho hp hs' hm hsel hd hd' hk hW
    hG hsmall hgauss hc hn hh hf hl hk' D s hell htan ha hv hcompact hsub hu hopen hw
    Z₀ hsc hY hZ hloc A₁ E₁ W₁ hiA hiE hiW
  obtain ⟨ζ,_,hζ,_,_,_,happrox⟩ := band_curl_scale_extension hp ho hcompact hsub hu hopen hs'
    (measurableSet_gap_surface hs) hm F Y₀ hY hZ hloc
  let Y := fun x => ζ x • Y₀ x
  let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
  obtain ⟨L,hL⟩ := happrox Y (Or.inl rfl)
  obtain ⟨M,hM⟩ := happrox Z (Or.inr rfl)
  have heq : EqOn Y Y₀ (closure D) := by
    intro x hx
    unfold Y
    rw [show ζ x = 1 from (hζ x hx).self_of_nhds,one_smul]
  have hZ' : ContinuousOn Z (closure D) := by
    refine (hZ.mono hsub).congr ?_
    intro x hx
    unfold Z Z₀
    rw [heq hx]
  have ht (x) (hx : x ∈ S) : ⟪N x,Y x⟫ = 0 := by
    obtain ⟨g,hg,hg'⟩ := flux_normal_chart hs hx (hc x hx) (eventually_mem_nhdsWithin.mono hn)
    have h := htan x hx
    unfold Y
    rw [real_inner_smul_right,hg'.self_of_nhdsWithin hx]
    rcases (tube_local_shape hs hx hg).imp And.left And.left with h'|h'
    · rw [h'] at h
      rw [h,mul_zero]
    rw [h',inner_neg_left,neg_eq_zero] at h
    rw [h,mul_zero]
  have happ := hann (a := a) (d' := d') (E := E) (L := L) (M := M) (Y₀ := Y₀)
    hs ho hp hs' hm hsel hc hn hh hf hl hk' hell ht (by
      intro x hx
      rw [heq (subset_closure hx)]
      exact ⟨htan x hx.1,ha x hx⟩) hv (by
      intro x hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hζ x (subset_closure hx))] with y hy
      change ζ y = 1 at hy
      simp only [Y,hy,one_smul]) (by
      intro x hx
      obtain ⟨m,O,b,hO,hx',_,hb⟩ := hw x (hsub (subset_closure hx))
      exact ⟨m,O,b,hO,hx',hb⟩) hL hM hsc hZ' hiA hiE hiW
  refine ⟨Y,fun x => √(∑ i : Fin 3, ‖svProj (gapBaseNormal S x x) (M i x)‖^2),
    heq,happ.1,happ.2,?_,?_⟩
  · intro j
    apply tsum_congr
    intro p
    obtain ⟨_,_,_,_,_,_,_,hend⟩ := band_curl_scale_polar hs hp ho hd hd' hk hW hsel
      hG hsmall hgauss p.property
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro θ hθ
    obtain ⟨hlt,_,hm'⟩ := hend θ hθ
    let x := (A p (T p θ,θ)).1
    have hx : x ∈ S := (hm' _ ⟨hlt,le_rfl⟩).1
    have hv' : f x^2 * ‖Z x‖ * j x = f x^2 * ‖Z₀ x‖ * j x := by
      by_cases h : f x = 0
      · simp [h]
      unfold Z Z₀
      rw [heq (subset_closure (show x ∈ D from ⟨hx,h⟩))]
    unfold fluxScalarWeight
    dsimp only
    rw [hv']
  refine band_curl_scale_acl (Y := Z) (L := M) hs hp ho hd hd' hk hW hsel hG hsmall hgauss ?_
  intro i
  obtain ⟨ψ,hψ,hg,hi,ht',hp',_⟩ := hM i
  exact ⟨ψ,hψ,hg,hi,ht',hp'⟩

end RemovableSingularityLean.Weights
