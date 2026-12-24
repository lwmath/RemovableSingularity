/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeGeometry
public import RemovableSingularityLean.Weights.BandCurlWeak
public import RemovableSingularityLean.Weights.BandCurlGlue
public import RemovableSingularityLean.Weights.BandMomentMixedMeasure
public import RemovableSingularityLean.Weights.BandMomentResidualSum
public import RemovableSingularityLean.Weights.BandMomentRareCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The absolute weak curl in the annular residual

§7. Keep the very same physical field as in the
divergence estimate. Its curl in annular units is represented in
absolute value by R² times the physical density. The mixed and
terminal terms use the same cutoff and moment profile.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "μ" => surfaceMeasure E3

theorem band_curl_estimate (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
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
    ∀ {i j : ℕ}, i ≤ j → (∀ l < j+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Monotone f → (∀ z, z ≤ -1 → f z = 0) →
    (∀ z, 0 ≤ z → f z = 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0:ℝ) τ₀, ∀ᶠ M : ℝ in atTop,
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
    ∀ (H Y₀ : E3 → E3) (curl : E3 → ℝ), Measurable H → Measurable curl →
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
    let w := bandMass (U i) x (n x)
    let V := fun y => bandZ S (U i) (θ i) (bandPoint x (n x) y)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let b := fun y => a y x
    let m := fun y => bandMass (U i) (p x) (n x) (b y)
    let Z := fun y => bandZ S (U i) (θ i) (bandHit p n a y x)
    H x = svProj (ν x) (interiorAverage s w g (θ i) T V 0) ∧
    curl x = |edgeAverage s w g (θ i) T (fun _ _ y => -tubeCross (ν x) (Y y)) V 0| ∧
    Y₀ x = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
    curl x = |edgeAverage s m g (θ i) T (fun _ _ y => -tubeCross (ν x) (Y y)) Z 0|) →
    let V₀ := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    ∃ E : E3 → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧ LocallyIntegrableOn E I μ ∧
      (∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (d : E3 → ℝ), IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
          (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
        IntegrableOn d (S ∩ O) μ ∧ higherLocalTest S O 1 d 0 (bandCurlFlux n V₀) 0 ∧
        ∀ᵐ x ∂(μ).restrict (S ∩ O), E x = |d x|) ∧
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂(μ).restrict V,
      |‖x‖^2 * E x| ≤ L/(D x)^2) ∧
    ∀ {N : Finset ℕ} {O : ℕ → Set E3} {R : ℕ → ℝ} {w h s : ℕ → E3 → ℝ},
    let a := fun n (x : E3) => (R n)⁻¹ • x
    let u := fun n x => (O n).indicator (h n) (a n x)
    let r := fun n (y : E3) => R n^2 * E (R n • y)
    let z := fun n y => h n y * √(w n y * ψ (s n y))
    let v := fun n y => |r n y| + s n y^2*|r n y|^2
    let G' := fun n => bandAnnularMomentDensity (U (j+1)) (u n) (s n ∘ a n) f η
      (bandCutoff (δ (j+1+1)*M)/1000) (R n)
    (∀ n ∈ N, 0 < R n ∧ MeasurableSet (O n) ∧ (∀ y ∈ O n, R n • y ∉ V → h n y = 0) ∧
      (∀ x ∈ V, u n x ≠ 0 → w n (a n x) = U (j+1) x) ∧
      IntegrableOn (fun y => z n y^2 * v n y) (O n) μ ∧ IntegrableOn (G' n) V radialMeasure) →
    (∀ x ∈ V, χ x^2 = ∑ n ∈ N, u n x^2) →
    (∀ x ∈ V, ∀ n ∈ N, u n x ≠ 0 → 0 < s n (a n x) ∧
      s n (a n x) ≤ A₀*(‖x‖/R n)*D x ∧ |log (D x)-log (s n (a n x))| ≤ A₀) →
    (∑ n ∈ N, ∫ y in O n, z n y^2 * v n y ∂μ) ≤
      t*η^2*(∑ n ∈ N, ∫ x in V, G' n x ∂radialMeasure) + 1 := by
  intro D ν k hk hsup hk₀ hone heven A ϑ hA hϑ hϑ' η t A₀ hη ht hA₀
  obtain ⟨C,H₀,_,hH₀,hedge⟩ :=
    band_curl_weak hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hA hk hsup hk₀ hone
  obtain ⟨K',hK',hgeo⟩ :=
    band_cube_geometry hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hk hsup hk₀ hone heven hA hϑ hϑ'
  obtain ⟨σ,hσ,hsum⟩ := band_moment_residual_sum hη.1 ht hA₀ hH₀ hK'.le
  obtain ⟨J₀,hJ₀,hline⟩ := hgeo (half_pos hσ)
  refine ⟨max J₀ (C/σ),hJ₀.trans (le_max_left _ _),?_⟩
  intro J hJ
  have hj := (le_max_left _ _).trans hJ
  have hj' := hJ₀.trans hj
  have hcJ : C/J ≤ σ :=
    (div_le_iff₀ (zero_lt_one.trans_le hj')).mpr ((div_le_iff₀' hσ).mp
      ((le_max_right _ _).trans hJ))
  obtain ⟨c₀,hc₀,hc₁,hop⟩ := hline J hj
  refine ⟨c₀,hc₀,hc₁,?_⟩
  intro c hc α K₁ C' H' ε hα hα' hK₁ hC' hH' hcη δ hd hstep i j hij hθ f hf hm hl hu
  obtain ⟨τ₀,hτ₀,hg⟩ := hop c hc (ε := ε) hα hα' hK₁ (le_refl 1) hη hcη hd hstep
    hij hθ hf hm hl hu (σ/2) (half_pos hσ)
  refine ⟨min τ₀ (1/6),lt_min hτ₀ (by norm_num),?_⟩
  intro τ hτ
  have hτ' := hτ.2.trans (min_le_left _ _)
  have hτ'' : 3*τ ≤ 1/2 := by linarith only [hτ.2.trans (min_le_right _ _)]
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  have h := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hrare := band_moment_rare_core (j := j) hs hp h hd hδ ⟨hα,hα'⟩
    ⟨hc.1.le,hc.2.trans hc₁⟩ ⟨hη.1,hη.2.le⟩ hC' hτ'' hA J zero_lt_one hσ
  filter_upwards [hg,hedge hd hδ (j+1) hσ,hrare,eventually_ge_atTop (0:ℝ)]
    with M hg' he' hr hM
  intro U θ Φ T g I V ψ hmass hnorm hreg hgrad hmoment hcost H Y₀ curl hH hcurl hval V₀
  have hi := Nat.lt_succ_of_le hij
  obtain ⟨hw,hw'⟩ := hreg i hi.le
  have hθi := hθ i hi
  have hweak := he' i (Finset.mem_range.mpr hi) (U i) (θ i) ((half_pos hϑ).trans_le hθi.1)
    hθi.2 hw hw' (hgrad i hi) hj' Y₀ curl (fun x hx p n s a ha => (hval x hx p n s a ha).2.2)
  let B := bandExceptional S (U i) (θ i) (δ (i+1)*M) J
  let L := fun x => curl x + ((C/J + σ)/(D x)^2 + B.indicator (fun _ => H₀/(D x)^2) x)
  obtain ⟨E,hE,hE₀,hint,heq,hloc⟩ := band_curl_glue (I := I) (V := V₀) hs
    (fun _ hx => hx.1.1) L hweak
  refine ⟨E,hE,hE₀,hint,hloc,?_⟩
  intro χ hχ hχ' hχ₁
  have hV := count_core_measurable hs hp M δ (j+1)
  have hW' (x) (hx : x ∈ V) := (hreg (j+1) le_rfl).1 x (count_core_subset _ _ _ _ hx)
  obtain ⟨hpt,hint'⟩ := hg' hmass hnorm hreg hgrad hmoment hC' hH' hτ.1.le hτ'
    (hcost j (Nat.lt_succ_self _)) H (fun x => |curl x|) (fun x => -tubeCrossL (ν x))
    hH (continuous_abs.measurable.comp hcurl) (fun _ _ => Or.inr rfl) (by
      intro x hx p n s a ha
      have hh := hval x hx p n s a ha
      exact ⟨hh.1,(congrArg abs hh.2.1).trans (abs_abs _)⟩)
  let b := fun x => χ x^2 * ψ (D x)
  obtain ⟨_,_,hi₁,hi₂,_,hm'⟩ := hint' χ hχ hχ' hχ₁ b (Or.inr rfl) (fun _ => 1) (by
    intro x hx v n hv hn
    simp [contDiffAt_const])
  obtain ⟨hT,hY,hmixed,hbound⟩ := band_moment_mixed_measure (m := curl) (χ := χ)
    (φ := f) (η := η) (le_refl (σ/2)) (le_refl (σ/2)) hσ.le (measurableSet_gap_surface hs) hV hW'
    (fun x hx => (hpt x hx).2.2) hi₁ hi₂ hm'
  have hrare' := (hr i hi hf hm hl hu hw hw' (hgrad i hi) hcost χ hχ' b (Or.inr rfl)).1
  have hsub' : V ⊆ I := fun _ hx =>
    (band_rare_nesting hd hδ hM hi hx.1 (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  have hres' := ae_restrict_of_ae_restrict_of_subset hsub' heq
  have hrad : (radialMeasure.restrict V) ≪ (μ).restrict V := by
    rw [radialMeasure,restrict_withDensity hV]
    exact withDensity_absolutelyContinuous _ _
  have hb : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  constructor
  · refine ⟨σ+σ+H₀+K',by positivity,?_⟩
    filter_upwards [hres',ae_restrict_mem hV] with x hx hx'
    have hmix' := hbound 1 hb x hx'
    rw [one_mul] at hmix'
    let B' := bandExceptional S (U i) (θ i) (δ (i+1)*M) J
    have hu' : B'.indicator (fun _ => H₀/(D x)^2) x ≤ H₀/(D x)^2 := by
      by_cases h : x ∈ B'
      · exact le_of_eq (indicator_of_mem h _)
      rw [indicator_of_notMem h]
      positivity
    rw [add_div,add_div]
    have hterm := add_le_add (add_le_add (div_le_div_of_nonneg_right
      (add_le_add_left hcJ σ) (sq_nonneg (D x))) hu') hmix'
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hE₀ _))]
    refine hx.trans ?_
    unfold L
    rw [add_comm]
    exact (add_le_add_right (le_abs_self (curl x)) _).trans hterm
  intro N' O R w u₀ s a u r z v G' hc' hpart hscale
  have h := hsum (m := curl) (χ := χ) (B := bandExceptional S (U i) (θ i) (δ (i+1)*M) J)
    (V := O) (R := R) (w := w) (c := u₀) (s := s) (r := r)
    hf hm hl hu (Nat.zero_lt_succ j) hcJ (le_refl σ) hb hV hW' (N := N') (by
      intro n hn
      simpa only [one_mul] using hc' n hn) hpart hscale hT hY hmixed hrare'
  simp only [one_mul] at h
  apply h
  filter_upwards [hrad.ae_le hres',ae_restrict_mem hV] with x hx hx'
  intro n hn _
  have hR := (hc' n hn).1
  have h₀ : (‖x‖/R n)^2 * r n (a n x) = ‖x‖^2 * E x := by
    unfold r a
    rw [smul_inv_smul₀ hR.ne']
    field_simp
  refine ⟨by simpa only [one_mul] using hbound 1 hb x hx',?_⟩
  rw [h₀,abs_of_nonneg (mul_nonneg (sq_nonneg _) (hE₀ _)),add_comm _ |curl x|]
  exact hx.trans (add_le_add_left (le_abs_self (curl x)) _)

end RemovableSingularityLean.Weights
