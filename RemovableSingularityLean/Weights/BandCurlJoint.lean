/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlEstimate
public import RemovableSingularityLean.Weights.BandMomentDivEstimate
import RemovableSingularityLean.Weights.BandSwitchTensor
import RemovableSingularityLean.Weights.BandSheetBound
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# The two residuals of the same physical field

§7. One choice of bandwidth, step and tolerance works
for all pairs of indices in a finite iteration. Use the same weights,
annuli and tests in both estimates and keep the rectangle identity.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "μ" => surfaceMeasure E3

private theorem band_curl_finite (m : ℕ) {p : ℕ → ℝ → ℝ → Prop}
    (h : ∀ i ≤ m, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc (0:ℝ) t₀, ∀ᶠ M in atTop, p i t M) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc (0:ℝ) t₀, ∀ᶠ M in atTop, ∀ i ≤ m, p i t M := by
  induction m with
  | zero =>
    obtain ⟨u,hu,h₀⟩ := h 0 le_rfl
    refine ⟨u,hu,fun t ht => (h₀ t ht).mono ?_⟩
    intro M hM i hi
    rwa [Nat.eq_zero_of_le_zero hi]
  | succ m ih =>
    obtain ⟨u,hu,h₁⟩ := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    obtain ⟨v,hv,h₂⟩ := h (m+1) le_rfl
    refine ⟨min u v,lt_min hu hv,?_⟩
    intro t ht
    filter_upwards [h₁ t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩,
      h₂ t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩] with M hm hm'
    intro i hi
    rcases hi.eq_or_lt with h'|h'
    · rwa [h']
    exact hm i (Nat.le_of_lt_succ h')

theorem band_curl_joint (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ {k : ℝ → ℝ}, ContDiff ℝ 1 k →
    Function.support k ⊆ Icc (-1) 1 → (∀ v, 0 ≤ k v) → (∫ v, k v = 1) →
    Function.Even k → ∀ {A ϑ : ℝ}, 0 ≤ A →
    0 < ϑ → ϑ ≤ 1 → ∀ {η t A₀ : ℝ}, η ∈ Ioo (0:ℝ) 1 →
    0 < t → 0 < A₀ →
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/6 ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
    ∀ {α K₁ C' H' ε : ℝ}, 0 < α → α ≤ 1 → 0 ≤ K₁ → 1 ≤ C' → 8 ≤ H' →
    c < (1/1000)*η/8 → ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
    ∀ m : ℕ, (∀ l < m+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Monotone f → (∀ z, z ≤ -1 → f z = 0) →
    (∀ z, 0 ≤ z → f z = 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0:ℝ) τ₀, ∀ᶠ M : ℝ in atTop,
    ∀ j ≤ m, ∀ i ≤ j,
    let U := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let Φ := fun l => countPhi S (U l) k (θ l) (δ (l+1)*M) J
    let T := bandLength (δ (i+1)*M)
    let g := scaledKernel k (δ (i+1)*M) J
    let I := countDomain S M δ (i+1)
    let V := countCore S M δ (j+1)
    let ψ := bandPsi f η (bandCutoff (δ (j+1+1)*M)/1000)
    0 < initialMass S α ε M →
    (∀ l < j+1, 0 < countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c) →
    (∀ l ≤ j+1, (∀ x ∈ countDomain S M δ l, 0 < U l x) ∧
      bandRegular E3 S (countDomain S M δ l) (U l)) →
    (∀ l < j+1, ∀ x ∈ countDomain S M δ l, D x * ‖bandZ S (U l) (θ l) x‖ ≤ A) →
    (∀ l ≤ j, IntegrableOn (bandMomentDensity S (U l) f η M δ l)
        (countInterior S M δ l) radialMeasure ∧
      (∫ x in countInterior S M δ l, bandMomentDensity S (U l) f η M δ l x ∂radialMeasure) ≤ K₁) →
    (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c f η C' H' τ) →
    ∃ (H Y₀ : E3 → E3) (mixed curl square mass B₀ : E3 → ℝ),
    Measurable H ∧ Measurable Y₀ ∧ Measurable mixed ∧ Measurable curl ∧
    Measurable square ∧ Measurable mass ∧ Measurable B₀ ∧
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
    let ν := gapBaseNormal S x x
    let w := bandMass (U i) x (n x)
    let V := fun y => bandZ S (U i) (θ i) (bandPoint x (n x) y)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let P := joP F (x,ν)
    let Q := fun y => (toDual ℝ E3).symm (P (Y y))
    let b := fun y => a y x
    let m := fun y => bandMass (U i) (p x) (n x) (b y)
    let Z := fun y => bandZ S (U i) (θ i) (bandHit p n a y x)
    let av := fun D : ℝ → ℝ => ∫ u, bandA g (θ i) s 0 b m T D u ∂biasMeasure
    H x = svProj ν (interiorAverage s w g (θ i) T V 0) ∧
    Y₀ x = vectorDropAverage s w g (θ i) T Y 0 ∧
    mixed x = edgeAverage s w g (θ i) T (fun _ _ => Q) V 0 ∧
    curl x = |edgeAverage s w g (θ i) T (fun _ _ y => -tubeCross ν (Y y)) V 0| ∧
    H x = (∫ u, bandH g (θ i) s b m T (fun y => svProj ν (Z y)) u ∂biasMeasure) ∧
    Y₀ x = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
    mixed x = edgeAverage s m g (θ i) T (fun _ _ => Q) Z 0 ∧
    curl x = |edgeAverage s m g (θ i) T (fun _ _ y => -tubeCross ν (Y y)) Z 0| ∧
    square x = av (fun y => P (Y y) (Y y)) ∧ mass x = av (fun _ => 1) ∧
    B₀ x = ∑ j ∈ switchPairs s 0 T, bandSwitchFactor P Y j * switchRectangle s m g (θ i) j) ∧
    let V₀ := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    ∃ d : E3 → ℝ, (∀ x ∈ I, 0 ≤ B₀ x ∧ B₀ x ≤ K₀ / (D x)^2) ∧
      (∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        higherLocalTest S O 1 d 0 (bandHeightFlux F S V₀) 0) ∧
      (∀ A ⊆ I, IsCompact A → IntegrableOn d A μ) ∧
      (∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → IsCompact (S ∩ tsupport ψ) → S ∩ tsupport ψ ⊆ I →
      let f := fun x => ψ x * d x
      let z := fun x => ⟪fluxIntrinsicTensor F S x (V₀ x),gapBaseGradient S ψ x⟫
      IntegrableOn f S μ ∧ IntegrableOn z S μ ∧ (∫ x in S, f x ∂μ) = ∫ x in S, z x ∂μ) ∧
      (∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
        let f := fun x => ψ x * d x
        let z := fun x => ⟪fluxIntrinsicTensor F S x (V₀ x),gapBaseGradient S ψ x⟫
        IntegrableOn f I μ ∧ IntegrableOn z I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, z x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x) ∧
      (∀ (v q : E3 → ℝ) (R C : ℝ), 0 < R → 0 ≤ C →
        (∃ b, LipschitzOnWith b v I) → HasCompactSupport (I.domRestrict v) →
        (∀ x ∈ I, v x ≠ 0 → -C ≤ R^2 * q x) →
        let u := fun x => (R/‖x‖)^2 * B₀ x
        let r := fun x => R^2*d x - (R/‖x‖)^2 * square x - mass x*(R^2*q x) - u x
        let W := gapBaseGradient S v
        let G := fun x => R^2 * joP F (x,ν x) (W x) (W x) + v x^2 * (C + |r x|)
        let A := fun x => v x^2 * u x
        let B := fun x => A x * (D x^2 * B₀ x)
        IntegrableOn G I μ → IntegrableOn A I μ ∧ IntegrableOn B I μ ∧
          (∫ x in I, A x ∂μ) ≤ (∫ x in I, G x ∂μ) ∧
          (∫ x in I, B x ∂μ) ≤ K₀ * (∫ x in I, G x ∂μ)) ∧
    ∃ E : E3 → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧ LocallyIntegrableOn E I μ ∧
      (∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (d : E3 → ℝ), IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
          (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
        IntegrableOn d (S ∩ O) μ ∧ higherLocalTest S O 1 d 0 (bandCurlFlux n V₀) 0 ∧
        ∀ᵐ x ∂(μ).restrict (S ∩ O), E x = |d x|) ∧
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    ∀ q : E3 → ℝ, (∀ x ∈ V, ∃ E : Fin 2 → E3, Orthonormal ℝ E ∧
      (∀ j, ⟪ν x,E j⟫ = 0) ∧
      q x = joQ F (x,ν x) E (fun j => gapTangentialShape S (gapBaseNormal S x) x (E j))) →
    (∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ ∀ᵐ x ∂(μ).restrict V,
      |‖x‖^2 * d x - square x - mass x*(‖x‖^2 * q x) - B₀ x| ≤ L₁/(D x)^2 ∧ |‖x‖^2 * E x| ≤ L₂/(D x)^2) ∧
    ∀ {N : Finset ℕ} {O : ℕ → Set E3} {R : ℕ → ℝ} {w h s : ℕ → E3 → ℝ},
    let a := fun n (x : E3) => (R n)⁻¹ • x
    let u := fun n x => (O n).indicator (h n) (a n x)
    let r := fun n (y : E3) =>
      let x := R n • y
      R n^2 * d x - (R n/‖x‖)^2 * square x - mass x*(R n^2 * q x) - (R n/‖x‖)^2 * B₀ x
    let z := fun n y => h n y * √(w n y * ψ (s n y))
    let v := fun n y => |r n y| + s n y^2*|r n y|^2
    let r' := fun n (y : E3) => R n^2 * E (R n • y)
    let v' := fun n y => |r' n y| + s n y^2*|r' n y|^2
    let G' := fun n => bandAnnularMomentDensity (U (j+1)) (u n) (s n ∘ a n) f η
      (bandCutoff (δ (j+1+1)*M)/1000) (R n)
    (∀ n ∈ N, 0 < R n ∧ MeasurableSet (O n) ∧ (∀ y ∈ O n, R n • y ∉ V → h n y = 0) ∧
      (∀ x ∈ V, u n x ≠ 0 → w n (a n x) = U (j+1) x) ∧
      IntegrableOn (fun y => z n y^2 * v n y) (O n) μ ∧
      IntegrableOn (fun y => z n y^2 * v' n y) (O n) μ ∧ IntegrableOn (G' n) V radialMeasure) →
    (∀ x ∈ V, χ x^2 = ∑ n ∈ N, u n x^2) →
    (∀ x ∈ V, ∀ n ∈ N, u n x ≠ 0 → 0 < s n (a n x) ∧
      s n (a n x) ≤ A₀*(‖x‖/R n)*D x ∧ |log (D x)-log (s n (a n x))| ≤ A₀) →
    let b := ∑ n ∈ N, ∫ x in V, G' n x ∂radialMeasure
    (∑ n ∈ N, ∫ y in O n, z n y^2 * v n y ∂μ) ≤ t/2*η^2*b + 1 ∧
    (∑ n ∈ N, ∫ y in O n, z n y^2 * v' n y ∂μ) ≤ t/2*η^2*b + 1 ∧
    (∑ n ∈ N, ∫ y in O n, z n y^2 * (v n y + v' n y) ∂μ) ≤ t*η^2*b + 2 := by
  intro F D ν
  obtain ⟨K₀,hK₀,hdiv⟩ :=
    band_moment_div_estimate hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hN' := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hF (x) (hx : x ∈ S) : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx).1))
      (norm_ne_zero_iff.mp ((norm_gapBaseNormal hs hx).trans_ne one_ne_zero))
  obtain ⟨_,_,hP⟩ := band_switch_tensor he hG htarget
  have hP' (x) (hx : x ∈ S) (v) : 0 ≤ joP F (x,ν x) v v :=
    (hP x (ball_subset_closedBall (hp.1 hx).1) _ (norm_gapBaseNormal hs hx) v).1
  refine ⟨K₀,hK₀,?_⟩
  intro k hk hsup hk₀ hone heven A ϑ hA hϑ hϑ' η t A₀ hη ht hA₀
  obtain ⟨J₁,hJ₁,h₁⟩ := hdiv hk hsup hk₀ hone heven hA hϑ hϑ' hη (half_pos ht) hA₀
  obtain ⟨J₂,_,h₂⟩ :=
    band_curl_estimate hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hk hsup hk₀ hone heven hA hϑ hϑ' hη (half_pos ht) hA₀
  refine ⟨max J₁ J₂,hJ₁.trans (le_max_left _ _),?_⟩
  intro J hJ
  obtain ⟨c₁,hc₁,hc₁',hd₁⟩ := h₁ J ((le_max_left _ _).trans hJ)
  obtain ⟨c₂,hc₂,_,hd₂⟩ := h₂ J ((le_max_right _ _).trans hJ)
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,(min_le_left _ _).trans hc₁',?_⟩
  intro c hc α K₁ C' H' ε hα hα' hK₁ hC' hH' hcη δ hd hstep m hθ f hf hm hl hu
  refine band_curl_finite m ?_
  intro j hj
  refine band_curl_finite j ?_
  intro i hij
  have hθ' (l) (hl : l < j+1) := hθ l (hl.trans_le (Nat.succ_le_succ hj))
  obtain ⟨τ₁,hτ₁,hi₁⟩ := hd₁ c ⟨hc.1,hc.2.trans (min_le_left _ _)⟩ (ε := ε)
    hα hα' hK₁ hC' hH' hcη hd hstep hij hθ' hf hm hl hu
  obtain ⟨τ₂,hτ₂,hi₂⟩ := hd₂ c ⟨hc.1,hc.2.trans (min_le_right _ _)⟩ (ε := ε)
    hα hα' hK₁ hC' hH' hcη hd hstep hij hθ' hf hm hl hu
  refine ⟨min τ₁ τ₂,lt_min hτ₁ hτ₂,?_⟩
  intro τ hτ
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  filter_upwards [hi₁ τ ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩,
    hi₂ τ ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩,
    band_frame hs hp hN' hd hδ (j+1)] with M hdiv' hcurl' hfr
  intro U θ Φ T g I V ψ hmass hnorm hreg hgrad hmoment hcost
  obtain ⟨H,Y₀,mixed,curl,square,mass,B₀,hH,hY₀,hmix,hcurl,hsq,hmass',hB₀,hval,
      d,hB,hloc,hint,htest,hD⟩ := hdiv' hmass hnorm hreg hgrad hmoment hcost
  obtain ⟨E,hE,hE₀,hEL,hET,hC⟩ :=
    hcurl' hmass hnorm hreg hgrad hmoment hcost H Y₀ curl hH hcurl (by
      intro x hx p n s a ha
      obtain ⟨h₁,_,_,h₄,_,h₆,_,h₈,_⟩ := hval x hx p n s a ha
      exact ⟨h₁,h₄,h₆,h₈⟩)
  let V₀ := fun x => ‖x‖⁻¹ • svProj (ν x) (Y₀ x)
  have ht' := band_curl_count_test (M := M) (δ := δ) (i := i) (Y := V₀) hs hp hF
    (fun x _ => chartIntegrand_smul φ hG x) hint htest
  refine ⟨H,Y₀,mixed,curl,square,mass,B₀,hH,hY₀,hmix,hcurl,hsq,hmass',hB₀,
    hval,d,hB,hloc,hint,htest,ht',?_,E,hE,hE₀,hEL,hET,?_⟩
  · refine band_curl_switch_test (H := square) (α := mass) hs hp hF hP' hK₀ hB₀ hB ht' ?_
    intro x hx R C q hR hC hq
    have hi := Nat.lt_succ_of_le hij
    obtain ⟨p,n,s,a,hfr'⟩ := hfr i (Finset.mem_range.mpr hi) x hx
    obtain ⟨_,_,_,_,_,hV,_,_,hH,hmass,_⟩ := hval x hx p n s a hfr'
    have hJ' : 0 < J := zero_lt_one.trans_le (hJ₁.trans ((le_max_left _ _).trans hJ))
    have hg : Continuous g := (contDiff_scaledKernel hk _ J).continuous
    have hsup' := scaledKernel_support hsup hJ' (δ (i+1)*M)
    have hgi : Integrable g := hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup')
    have hθi := (half_pos hϑ).trans_le (hθ' i hi).1
    have hT : 0 < T := exp_pos _
    have hfield := band_moment_field_energy (F := F) hfr' hx.1.2.1 (hreg i hi.le).1 hg hgi
      (fun _ hz => (hsup' hz).2) ((integral_scaledKernel hJ' k _).trans hone) hθi hT
      (scaledKernel_nonneg hk₀ hJ' _) hR hC hq (hB x hx).1 (d x) (V₀ x)
      (hF x hx.1.1) (chartIntegrand_smul φ hG x) (norm_gapBaseNormal hs hx.1.1)
      (fun v _ => hP' x hx.1.1 v) (by
        unfold V₀
        rw [smul_inv_smul₀ hx.1.2.1.ne',hV])
    rw [hH,hmass]
    exact ⟨hfield.2.1,hfield.2.2.1⟩
  intro χ hχ hχ' hχ₁ q hq
  obtain ⟨⟨L₁,hL₁,h₁'⟩,hdiv₀⟩ := hD χ hχ hχ' hχ₁ q hq
  obtain ⟨⟨L₂,hL₂,h₂'⟩,hcurl₀⟩ := hC χ hχ hχ' hχ₁
  refine ⟨⟨L₁,L₂,hL₁,hL₂,h₁'.and h₂'⟩,?_⟩
  intro N' O R w u₀ s a u r z v r' v' G' hc' hpart hscale b
  have hr := hdiv₀ (N := N') (O := O) (R := R) (w := w) (h := u₀)
    (s := s) (fun n hn => by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₇⟩ := hc' n hn
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₇⟩) hpart hscale
  have hr' := hcurl₀ (N := N') (O := O) (R := R) (w := w) (h := u₀)
    (s := s) (fun n hn => by
      obtain ⟨h₁,h₂,h₃,h₄,_,h₆,h₇⟩ := hc' n hn
      exact ⟨h₁,h₂,h₃,h₄,h₆,h₇⟩) hpart hscale
  refine ⟨hr,hr',?_⟩
  have heq : (∑ n ∈ N', ∫ y in O n, z n y^2 * (v n y + v' n y) ∂μ) =
      (∑ n ∈ N', ∫ y in O n, z n y^2 * v n y ∂μ) +
        (∑ n ∈ N', ∫ y in O n, z n y^2 * v' n y ∂μ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨_,_,_,_,h₅,h₆,_⟩ := hc' n hn
    rw [← integral_add h₅ h₆]
    simp only [mul_add]
  rw [heq]
  refine (add_le_add hr hr').trans_eq ?_
  change t/2*η^2*b + 1 + (t/2*η^2*b + 1) = t*η^2*b + 2
  ring

end RemovableSingularityLean.Weights
