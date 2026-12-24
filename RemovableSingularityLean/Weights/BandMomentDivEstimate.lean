/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeGeometry
public import RemovableSingularityLean.Weights.BandCubeGlobalEdge
public import RemovableSingularityLean.Weights.BandMomentMixedMeasure
public import RemovableSingularityLean.Weights.BandMomentResidualSum
public import RemovableSingularityLean.Weights.BandMomentRareCore
import RemovableSingularityLean.Weights.BandChartSwitch
import RemovableSingularityLean.Weights.BandSheetBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The divergence residual for the physical counts

§7. The same fields give the weak equation, the
mixed term and the annular residual. Choose the accuracy for
the squared term before the bandwidth. No uniform bound on the
current moment is used.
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

private theorem band_div_abs {a b m c : ℝ} (h : |a + m - b| ≤ c) :
    |a - b| ≤ c + |m| := by
  rw [show a - b = (a + m - b) - m by ring]
  exact (abs_sub _ _).trans (add_le_add_left h _)

theorem band_moment_div_estimate (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    ∀ q : E3 → ℝ, (∀ x ∈ V, ∃ E : Fin 2 → E3, Orthonormal ℝ E ∧
      (∀ j, ⟪ν x,E j⟫ = 0) ∧
      q x = joQ F (x,ν x) E (fun j => gapTangentialShape S (gapBaseNormal S x) x (E j))) →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂(μ).restrict V,
      |‖x‖^2 * d x - square x - mass x*(‖x‖^2 * q x) - B₀ x| ≤ L/(D x)^2) ∧
    ∀ {N : Finset ℕ} {O : ℕ → Set E3} {R : ℕ → ℝ} {w h s : ℕ → E3 → ℝ},
    let a := fun n (x : E3) => (R n)⁻¹ • x
    let u := fun n x => (O n).indicator (h n) (a n x)
    let r := fun n (y : E3) =>
      let x := R n • y
      R n^2 * d x - (R n/‖x‖)^2 * square x - mass x*(R n^2 * q x) - (R n/‖x‖)^2 * B₀ x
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
  intro F D ν
  obtain ⟨L,hL,hU⟩ := band_chart_switch he hG htarget hs hp
  obtain ⟨B,hB,hY⟩ := band_sheet_bound hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  refine ⟨4*L*B^2,by positivity,?_⟩
  intro k hk hsup hk₀ hone heven A ϑ hA hϑ hϑ' η t A₀ hη ht hA₀
  obtain ⟨C,H₀,_,_,hH₀,_,hedge⟩ :=
    band_cube_global_edge hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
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
  filter_upwards [hg,hedge hd hδ (j+1) hσ,hrare,hY hd (j+1),
    band_frame hs hp h hd hδ (j+1),eventually_ge_atTop (0:ℝ)]
    with M hg' he' hr hy hfr hM
  intro U θ Φ T g I V ψ hmass hnorm hreg hgrad hmoment hcost
  have hi := Nat.lt_succ_of_le hij
  obtain ⟨hw,hw'⟩ := hreg i hi.le
  have hθi := hθ i hi
  obtain ⟨H,Y₀,mixed,curl,square,mass,B₀,hH,hY₀,hmix,hcurl,hsq,hmass',hB₀,hval,
      d,hres,hloc,hint,htest⟩ :=
    he' i (Finset.mem_range.mpr hi) (U i) (θ i) ((half_pos hϑ).trans_le hθi.1)
      hθi.2 hw hw' (hgrad i hi) hj'
  refine ⟨H,Y₀,mixed,curl,square,mass,B₀,hH,hY₀,hmix,hcurl,hsq,hmass',hB₀,hval,d,
    ?_,hloc,hint,htest,?_⟩
  · intro x hx
    have hi' := Finset.mem_range.mpr hi
    obtain ⟨p,n,s,a,ha⟩ := hfr i hi' x hx
    obtain ⟨_,_,hn,hub,_⟩ := hU hx ha hw (hy i hi' x hx p n s a ha)
      ((half_pos hϑ).trans_le hθi.1) hk hsup hk₀ hone (zero_lt_one.trans_le hj')
    obtain ⟨_,_,_,_,_,_,_,_,_,_,heq⟩ := hval x hx p n s a ha
    rw [heq]
    exact ⟨Finset.sum_nonneg hn,hub⟩
  intro χ hχ hχ' hχ₁ q hq
  have hV := count_core_measurable hs hp M δ (j+1)
  have hW' (x) (hx : x ∈ V) := (hreg (j+1) le_rfl).1 x (count_core_subset _ _ _ _ hx)
  obtain ⟨hpt,hint'⟩ := hg' hmass hnorm hreg hgrad hmoment hC' hH' hτ.1.le hτ'
    (hcost j (Nat.lt_succ_self _)) H (fun x => |mixed x|) (fun x => tubeMetric F x (ν x))
    hH (continuous_abs.measurable.comp hmix) (fun _ _ => Or.inl rfl) (by
      intro x hx p n s a ha
      have hh := hval x hx p n s a ha
      exact ⟨hh.1, congrArg abs hh.2.2.1⟩)
  let b := fun x => χ x^2 * ψ (D x)
  obtain ⟨_,_,hi₁,hi₂,_,hm'⟩ := hint' χ hχ hχ' hχ₁ b (Or.inr rfl) (fun _ => 1) (by
    intro x hx v n hv hn
    simp [contDiffAt_const])
  obtain ⟨hT,hY,hmixed,hbound⟩ := band_moment_mixed_measure (m := mixed) (χ := χ)
    (φ := f) (η := η) (le_refl (σ/2)) (le_refl (σ/2)) hσ.le (measurableSet_gap_surface hs) hV hW'
    (fun x hx => (hpt x hx).2.2) hi₁ hi₂ hm'
  have hrare' := (hr i hi hf hm hl hu hw hw' (hgrad i hi) hcost χ hχ' b (Or.inr rfl)).1
  have hsub' : V ⊆ I := fun _ hx =>
    (band_rare_nesting hd hδ hM hi hx.1 (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  have hres' := ae_restrict_of_ae_restrict_of_subset hsub' hres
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
    obtain ⟨e,he₁,he₂,hq'⟩ := hq x hx'
    rw [hq']
    exact (band_div_abs (hx.2 e he₁ he₂)).trans hterm
  intro N' O R w u₀ s a u r z v G' hc' hpart hscale
  have h := hsum (m := mixed) (χ := χ) (B := bandExceptional S (U i) (θ i) (δ (i+1)*M) J)
    (V := O) (R := R) (w := w) (c := u₀) (s := s) (r := r)
    hf hm hl hu (Nat.zero_lt_succ j) hcJ (le_refl σ) hb hV hW' (N := N') (by
      intro n hn
      simpa only [one_mul] using hc' n hn) hpart hscale hT hY hmixed hrare'
  simp only [one_mul] at h
  apply h
  filter_upwards [hrad.ae_le hres',ae_restrict_mem hV] with x hx hx'
  intro n hn _
  obtain ⟨e,he₁,he₂,hq'⟩ := hq x hx'
  have h₀ := hx.2 e he₁ he₂
  have hR := (hc' n hn).1
  have hx₀ : 0 < ‖x‖ := hx'.1.2.1
  have heq : (‖x‖/R n)^2 * r n (a n x) =
      ‖x‖^2 * d x - square x - mass x*(‖x‖^2 * q x) - B₀ x := by
    unfold r a
    rw [smul_inv_smul₀ hR.ne']
    field_simp
  refine ⟨by simpa only [one_mul] using hbound 1 hb x hx',?_⟩
  rw [heq,hq']
  dsimp only at h₀
  exact band_div_abs h₀

end RemovableSingularityLean.Weights
