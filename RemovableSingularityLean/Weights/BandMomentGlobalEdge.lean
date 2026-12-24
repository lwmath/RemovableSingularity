/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentWeakEdge
public import RemovableSingularityLean.Weights.BandMomentFieldGlue
import RemovableSingularityLean.Weights.BandStep
import RemovableSingularityLean.LocalGeometry.JOTangent

/-!
# The negative divergence of the projected height average

§7. The representative A₀ uses the normal list
at the current point. Its equality in every frame is sufficient to
identify the fields on overlaps. The a.e. edge estimate and the
integrated identity now concern the same D on the entire stage.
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

theorem band_moment_global_edge (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    ∃ C H K₀ : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ K₀ ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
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
      ∀ A₀ : E3 → E3,
      (∀ x ∈ I, ∀ q n r b, bandFrame S M δ i x q n r b →
        let Y := fun y => bandRaise x (bandHeightForm q b x y)
        let m := fun y => bandMass W (q x) (n x) (b y x)
        A₀ x = ∫ u, bandA g θ r 0 (fun y => b y x) m T Y u ∂biasMeasure) →
      let V := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (A₀ x)
      let R := fun (x : E3) (v : ℝ) =>
        ∃ q n r b, bandFrame S M δ i x q n r b ∧
        let d := relativeCurvatureRadius S x
        let ν := gapBaseNormal S x x
        let Y := fun y => bandRaise x (bandHeightForm q b x y)
        let m := fun y => bandMass W (q x) (n x) (b y x)
        let Z := fun y => bandZ S W θ (bandHit q n b y x)
        let P := joP F (x,ν)
        let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
        let U := ∑ j ∈ switchPairs r 0 T, bandSwitchFactor P Y j * switchRectangle r m g θ j
        let av := fun Z₀ : ℝ → ℝ => ∫ u, bandA g θ r 0 (fun y => b y x) m T Z₀ u ∂biasMeasure
        (0 ≤ U ∧ U ≤ K₀ / d^2) ∧
        ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪ν,e j⟫ = 0) →
        let A := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
        ‖x‖ • V x = svProj ν (∫ u, bandA g θ r 0 (fun y => b y x) m T Y u ∂biasMeasure) ∧
        |‖x‖^2 * v - av (fun y => P (Y y) (Y y)) -
          av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e A) + edgeAverage r m g θ T Q Z 0 - U| ≤
            (C/J + ε)/d^2 + (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x
      ∃ D : E3 → ℝ, (∀ᵐ x ∂(μ).restrict I, R x (D x)) ∧
        (∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
          higherLocalTest S O 1 D 0 (bandHeightFlux F S V) 0) ∧
        (∀ A ⊆ I, IsCompact A → IntegrableOn D A μ) ∧
        ∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ I →
        let f := fun x => ψ x * D x
        let z := fun x => ⟪fluxIntrinsicTensor F S x (V x),gapBaseGradient S ψ x⟫
        IntegrableOn f S μ ∧ IntegrableOn z S μ ∧ (∫ x in S, f x ∂μ) = ∫ x in S, z x ∂μ := by
  intro F
  obtain ⟨C,H,K₀,hC,hH,hK₀,h⟩ := band_moment_weak_edge hN hW he hG htarget hk hsub hfin
    hball hs hp hstat hstable hB hκ hκs hn hone
  have hh := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have hF (x) (hx : x ∈ S) : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx).1))
      (norm_ne_zero_iff.mp ((norm_gapBaseNormal hs hx).trans_ne one_ne_zero))
  refine ⟨C,H,K₀,hC,hH,hK₀,?_⟩
  intro δ hd hstep N ε hε
  filter_upwards [h hd hstep N hε,band_frame hs hp hh hd hstep N] with M hm hframe
  intro i hi W θ hθ hθ' hw hreg hZ J hJ L g T I A₀ hA V R
  refine band_moment_field_glue (M := M) (δ := δ) (i := i) (V := V) hs hp hF R ?_
  intro c hc
  obtain ⟨p,n,s,a,hf⟩ := hframe i hi c hc
  let w := bandLabelAverage s W p n a g θ T
  let Y := fun x => ∑ y ∈ s with y ≠ 0, bandHeightField S (bandHeight p a y) (w y) x
  obtain ⟨O,D,ho,hco,hd',ht,hr⟩ := hm i hi c hc p n s a hf W θ hθ hθ' hw hreg hZ hJ
  refine ⟨O,D,Y,ho,hco,hd',ht,?_⟩
  filter_upwards [hr,ae_restrict_mem ((count_domain_measurable hs hp M δ (i+1)).inter
    ho.measurableSet)] with x hx hx'
  obtain ⟨q,r,b,hq,hU,hres⟩ := hx
  obtain ⟨e,he',ht'⟩ := jo_patch_frame (norm_gapBaseNormal hs hx'.1.1.1)
  have heq : Y x = V x := by
    have hz : ‖x‖ ≠ 0 := hx'.1.1.2.1.ne'
    unfold V
    rw [hA x hx'.1 q (n ∘ q) r b hq,← (hres e he' ht').1,inv_smul_smul₀ hz]
  refine ⟨heq,q,n ∘ q,r,b,hq,hU,?_⟩
  intro f hf₁ hf₂
  rw [← heq]
  exact hres f hf₁ hf₂

end RemovableSingularityLean.Weights