/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeOutputs
public import RemovableSingularityLean.Weights.BandCubeSwitchOutput
public import RemovableSingularityLean.Weights.BandMomentGlobalEdge
import RemovableSingularityLean.Weights.BandStep

/-!
# The two physical mixed terms and the global divergence

§6 and §7. The same measurable
fields occur on every ray and in the integrated weak equation. The
exchange density is the rectangle sum in every recentered frame.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace OrderedLine Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open IntrinsicFlux
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_cube_global_edge (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {B₀ : ℝ} (hB : 0 ≤ B₀)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκs : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) :
    let F := fun y w => chartIntegrand φ G (y,w)
    ∃ C H₀ K₀ : ℝ, 0 ≤ C ∧ 0 ≤ H₀ ∧ 0 ≤ K₀ ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B₀) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel κ L J
      let T := bandLength L
      let I := countDomain S M δ (i+1)
      ∃ (H A : E3 → E3) (mixed curl square mass U : E3 → ℝ),
      Measurable H ∧ Measurable A ∧ Measurable mixed ∧ Measurable curl ∧
      Measurable square ∧ Measurable mass ∧ Measurable U ∧
      (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let ν := gapBaseNormal S x x
      let w := bandMass W x (n x)
      let V := fun y => bandZ S W θ (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let P := joP F (x,ν)
      let Q := fun y => (toDual ℝ E3).symm (P (Y y))
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let av := fun D : ℝ → ℝ => ∫ u, bandA g θ s 0 b m T D u ∂biasMeasure
      H x = svProj ν (interiorAverage s w g θ T V 0) ∧
      A x = vectorDropAverage s w g θ T Y 0 ∧
      mixed x = edgeAverage s w g θ T (fun _ _ => Q) V 0 ∧
      curl x = |edgeAverage s w g θ T (fun _ _ y => -tubeCross ν (Y y)) V 0| ∧
      H x = (∫ u, bandH g θ s b m T (fun y => svProj ν (Z y)) u ∂biasMeasure) ∧
      A x = (∫ u, bandA g θ s 0 b m T Y u ∂biasMeasure) ∧
      mixed x = edgeAverage s m g θ T (fun _ _ => Q) Z 0 ∧
      curl x = |edgeAverage s m g θ T (fun _ _ y => -tubeCross ν (Y y)) Z 0| ∧
      square x = av (fun y => P (Y y) (Y y)) ∧ mass x = av (fun _ => 1) ∧
      U x = ∑ j ∈ switchPairs s 0 T, bandSwitchFactor P Y j * switchRectangle s m g θ j) ∧
      let V := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (A x)
      let R := fun (x : E3) (v : ℝ) =>
        let d := relativeCurvatureRadius S x
        let ν := gapBaseNormal S x x
        (0 ≤ U x ∧ U x ≤ K₀ / d^2) ∧
        ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪ν,e j⟫ = 0) →
        let L' := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
        |‖x‖^2 * v - square x - mass x * (‖x‖^2 * joQ F (x,ν) e L') + mixed x - U x| ≤
          (C/J + ε)/d^2 + (bandExceptional S W θ L J).indicator (fun _ => H₀/d^2) x
      ∃ D : E3 → ℝ, (∀ᵐ x ∂(μ).restrict I, R x (D x)) ∧
        (∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
          higherLocalTest S O 1 D 0 (bandHeightFlux F S V) 0) ∧
        (∀ A ⊆ I, IsCompact A → IntegrableOn D A μ) ∧
        ∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ I →
        let f := fun x => ψ x * D x
        let z := fun x => ⟪fluxIntrinsicTensor F S x (V x),gapBaseGradient S ψ x⟫
        IntegrableOn f S μ ∧ IntegrableOn z S μ ∧ (∫ x in S, f x ∂μ) = ∫ x in S, z x ∂μ := by
  intro F
  obtain ⟨C,H₀,K₀,hC,hH₀,hK₀,h⟩ := band_moment_global_edge hN hW he hG htarget hk hsub hfin
    hball hs hp hstat hstable hB hκ hκs hn hone
  have hh := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have hg (x) (hx : x ∈ S) (v : E3) (hv : ‖v‖ = 1) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,v) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx).1))
      (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
  have hhom (x) (_ : x ∈ S) : ∀ v (t : ℝ), F x (t • v) = |t| * F x v := chartIntegrand_smul φ hG x
  refine ⟨C,H₀,K₀,hC,hH₀,hK₀,?_⟩
  intro δ hd hstep N ε hε
  filter_upwards [h hd hstep N hε,band_cube_outputs he hG htarget hs hp hh hd hstep N,
    band_frame hs hp hh hd hstep N,band_segment_transverse hs hh hd N] with M hm hout hf ht
  intro i hi W θ hθ hθ' hw hreg hZ J hJ L g T I
  obtain ⟨H,A,mixed,curl,square,mass,hH,hA,hmix,hcurl,hsq,hmass,hval⟩ :=
    hout i hi hw hreg hκ.continuous hκs hθ (zero_lt_one.trans_le hJ)
  obtain ⟨U,hU,hue⟩ := band_cube_switch_output hs hp (hf i hi) (fun x hx => (ht i hi x hx).2.2)
    hg hhom (continuous_scaledKernel hκ.continuous L J) θ hw hreg
  obtain ⟨D,hD,hloc,hint,htest⟩ :=
    hm i hi W θ hθ hθ' hw hreg hZ hJ A
      (fun x hx p n s a ha => (hval x hx p n s a ha).2.2.2.2.2.1)
  refine ⟨H,A,mixed,curl,square,mass,U,hH,hA,hmix,hcurl,hsq,hmass,hU,?_,D,?_,hloc,hint,htest⟩
  · intro x hx p n s a ha ν w V Y P Q b m Z av
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀⟩ := hval x hx p n s a ha
    exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,hue x hx p n s a ha⟩
  filter_upwards [hD,ae_restrict_mem (count_domain_measurable hs hp M δ (i+1))] with x hx hx'
  obtain ⟨q,n,r,b,hq,hbound,hres⟩ := hx
  obtain ⟨_,_,_,_,_,_,heq,_,h₁,h₂⟩ := hval x hx' q n r b hq
  refine ⟨?_,?_⟩
  · rw [hue x hx' q n r b hq]
    exact hbound
  intro e he' hν L'
  rw [h₁,h₂,heq,hue x hx' q n r b hq]
  exact (hres e he' hν).2

end RemovableSingularityLean.Weights
