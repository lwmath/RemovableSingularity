/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeOutputs
public import RemovableSingularityLean.Weights.BandCubeComparison
public import RemovableSingularityLean.Weights.BandCubeContinuous
public import RemovableSingularityLean.Weights.BandCubeWeight
public import RemovableSingularityLean.Weights.BandCubeBound
public import RemovableSingularityLean.Weights.BandCubeSurface
public import RemovableSingularityLean.Weights.BandUniformPhi
public import RemovableSingularityLean.Weights.BandCubeSelection
public import RemovableSingularityLean.Weights.BandPathIteration
public import RemovableSingularityLean.Weights.BandInverseSquare
public import RemovableSingularityLean.Weights.BandCoreNext
public import RemovableSingularityLean.Weights.BandFixedCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two geometry estimates for the physical counts

§6. Fix the tolerance of the line theorem
using only the field bound and the chart. The previous moments enter
after the choices of bandwidth and step. Apply the estimate to either
physical pairing and either cutoff profile.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "μ" => surfaceMeasure E3

theorem band_cube_geometry (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (heven : Function.Even k) {A ϑ : ℝ} (hA : 0 ≤ A)
    (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    ∃ C : ℝ, 0 < C ∧ ∀ {ζ : ℝ}, 0 < ζ → ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/6 ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
    ∀ {α K₁ R η ε : ℝ}, 0 < α → α ≤ 1 → 0 ≤ K₁ → 1 ≤ R → η ∈ Ioo (0:ℝ) 1 →
    c < (1/1000)*η/8 → ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
    ∀ {i j : ℕ}, i ≤ j → (∀ l < j+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Monotone f → (∀ z, z ≤ -1 → f z = 0) →
    (∀ z, 0 ≤ z → f z = 1) → ∀ e : ℝ, 0 < e →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ᶠ M : ℝ in atTop,
    let U := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let Φ := fun l => countPhi S (U l) k (θ l) (δ (l+1)*M) J
    let Z := bandZ S (U i) (θ i)
    let T := bandLength (δ (i+1)*M)
    let g := scaledKernel k (δ (i+1)*M) J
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
    ∀ {C' H' τ : ℝ}, 1 ≤ C' → 8 ≤ H' → 0 ≤ τ → τ ≤ τ₀ →
    bandStepCosts S M δ j (initialWeight S α ε M) (U j) k α J c f η C' H' τ →
    ∀ (H : E3 → E3) (E : E3 → ℝ) (Q : E3 → E3 →L[ℝ] E3), Measurable H → Measurable E →
    (∀ x ∈ S, Q x = tubeMetric F x (ν x) ∨ Q x = -tubeCrossL (ν x)) →
    (∀ x ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i x p n s a →
      let w := bandMass (U i) x (n x)
      let V' := fun y => Z (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      H x = svProj (ν x) (interiorAverage s w g (θ i) T V' 0) ∧
      E x = |edgeAverage s w g (θ i) T (fun _ _ y => Q x (Y y)) V' 0|) →
    let X := fun x => P x (Z x) (Z x)
    let Y := fun x => Z x - c • H x
    let O := fun x => P x (Y x) (Y x)
    let r := fun x => 1/(D x)^2
    (∀ x ∈ V, X x ∈ Icc 0 (C*r x) ∧ O x ∈ Icc 0 (C*r x) ∧ E x ∈ Icc 0 (C*r x)) ∧
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    ∀ b : E3 → ℝ, (b = fun x => χ x^2) ∨ (b = fun x => χ x^2 * ψ (D x)) →
    ∀ q : E3 × E3 × E3 → ℝ,
    (∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
      ContDiffAt ℝ 1 q (x,v,n) ∧ ‖fderiv ℝ q (x,v,n)‖ ≤ R ∧
        R⁻¹ ≤ q (x,v,n) ∧ q (x,v,n) ≤ R ∧ q (x,v,-n) = q (x,v,n)) →
    let w := V.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * b x * U (j+1) x)
    let h := fun x => q (x,‖x‖⁻¹ • x,ν x)
    let W := fun a : E3 → ℝ => fun x => (w x*h x)*a x
    let I := fun a => ∫ x in S, W a x ∂μ
    IntegrableOn (W X) S μ ∧ IntegrableOn (W O) S μ ∧ IntegrableOn (W E) S μ ∧
    IntegrableOn (W r) S μ ∧
    √(I O) ≤ (1+ζ*c)*√(I X) + c*e*(1+√(I r)) ∧ I E ≤ (ζ+e)*I r + e := by
  intro F D ν P
  obtain ⟨B₀,L,B,hB₀,hL,hB,hcmp⟩ :=
    band_cube_comparison hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hk hsup hk₀ hone hA
  let C := 4*L*B^2
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hL) (one_le_pow₀ hB)
  have hc' := zero_lt_one.trans_le hC
  refine ⟨C,hc',?_⟩
  intro ζ hζ
  let z := ζ/C
  have hz : 0 < z := div_pos hζ hc'
  have hz' : z ≤ ζ := div_le_self hζ.le hC
  have hmin := half_pos hϑ
  obtain ⟨J₀,hJ₀,hop⟩ := band_cube_bound hz hmin hB hL hk hsup hk₀ hone
  refine ⟨J₀,hJ₀,?_⟩
  intro J hJ
  obtain ⟨c₀,hc₀,hc₀',hline⟩ := hop J hJ
  refine ⟨c₀,hc₀,hc₀',?_⟩
  intro c hc α K₁ R η ε hα hα' hK₁ hR hη hcη δ hd hstep i j hij hθ f hf hm hl hu e he'
  have hj := hJ₀.trans hJ
  have hj' := zero_lt_one.trans_le hj
  have hc₁ : c < 1 := (hc.2.trans hc₀').trans_lt (by norm_num)
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  have h := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hij' := Nat.lt_succ_of_le hij
  obtain ⟨η',H',hη',_,hpath⟩ := band_path_iteration hN hW he hG htarget hK hsub hfin hball
    hs hp hstat hstable hk hsup hk₀ hone (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo 0 1)
    ε hα hα' hj hA ⟨hc.1.le,hc₁⟩ hd hδ j i hij
  obtain ⟨D₀,hD₀,hphi⟩ := band_uniform_phi hA hK₁
  let β := L*B*B*z
  have hβ : 4*β = ζ := by
    calc
      _ = C*(ζ/C) := by unfold β z C;ring
      _ = ζ := mul_div_cancel₀ _ hc'.ne'
  have hβ' : 0 ≤ β := by linarith only [hβ,hζ]
  obtain ⟨ε',hε',hε'',hsum⟩ := band_cube_surface (hd (i+1)) hc.1 hη.2 hcη
    (zero_lt_one.trans_le hR) hc' hz hβ' he'
  let ξ := log (1+ε')/5
  have hξ : 0 < ξ := div_pos (log_pos (by linarith only [hε'])) (by norm_num)
  have hex : exp (5*ξ) - 1 ≤ ε' := by
    rw [show 5*ξ = log (1+ε') by unfold ξ;ring,exp_log (by positivity)]
    linarith
  obtain ⟨τ',hτ',hτξ,hweight⟩ := band_cube_weight (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hK (hsub.trans htarget) hball hs hp hstat hstable
    h hd hk.continuous hsup hk₀ hone hR hϑ hϑ' ⟨hc.1.le,hc₁.le⟩ hA hK₁ hj' hξ hij' hstep hθ
  let G' := exp (c*log D₀ + 3*ξ)
  have hG' : 1 ≤ G' := one_le_exp_iff.mpr (add_nonneg
    (mul_nonneg hc.1.le (log_nonneg hD₀)) (by positivity))
  refine ⟨ε',hε',?_⟩
  filter_upwards [hcmp hd hδ hij (H := H') (by norm_num : (0:ℝ) < 1/2) hη' hε' hτ',
    hsum G' (zero_le_one.trans hG'),hweight,hpath,
    hphi hs hp h hd hδ (j+1) hk.continuous hsup hk₀ hone heven hj' hα hα' hc.1.le hc₁
      hf hm hl hu hη.1,band_cube_selection hs hp h hd hδ hij,
    band_core_next hs hp h hd hδ (j+1),eventually_ge_atTop (0:ℝ)]
    with M hcomparison hsum' hdensity hmod hphi' hsel hnext hM
  intro U θ Φ Z T g V ψ hmass hnorm hreg hgrad hmoment C' H₀ τ hC' hH₀ hτ hτ₀ hcost H E Q
    hH hE hQ hrep X Y O r
  have hi := Finset.mem_range.mpr hij'
  have hθi := hθ i hij'
  have hθ₀ := hmin.trans_le hθi.1
  obtain ⟨hw,hw'⟩ := hreg i hij'.le
  have hpath' := hmod hmass (fun l hli => hnorm l (hli.trans hij'))
    (fun l hli => hgrad l (hli.trans hij')) (θ i) ((abs_of_pos hθ₀).trans_le hθi.2)
  obtain ⟨hpt,hgraph⟩ := hcomparison hθ₀ hθi.2 hj ⟨hc.1.le,hc₁.le⟩
    hw hw' (hgrad i hij') hpath' Q O E (fun x hx => hQ x hx) (by
      intro x hx p n s a ha
      obtain ⟨hh,heq⟩ := hrep x hx p n s a ha
      refine ⟨?_,heq⟩
      unfold O Y
      rw [hh])
  have hV : V ⊆ S := fun _ hx => hx.1.1
  have hdomain (x) (hx : x ∈ V) : x ∈ countDomain S M δ (i+1) :=
    (band_rare_nesting hd hδ hM hij' hx.1
      (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  have hbound (x) (hx : x ∈ V) := hpt x (hdomain x hx)
  refine ⟨hbound,?_⟩
  intro χ hχ hχ' hχ₁ b hb q hq w h W I
  obtain ⟨hfinite,t,u,s,A',hA',_,htail,hface,hcenter,hsel',hinterior⟩ :=
    hsel hmass hC' hH₀ ⟨hη.1,hη.2.le⟩ hf hm hl hu hχ' hχ₁ hcost b hb
  obtain ⟨hwj,hwj'⟩ := hreg (j+1) le_rfl
  have hcore := count_core_subset S M δ (j+1)
  have hcont : ContinuousOn (U (j+1)) V := fun x hx =>
    (band_regular_within hs hx.1.1 hx.1.2.1 hwj' (hcore hx)).continuousWithinAt.mono hV
  have hzcont : ContinuousOn Z V :=
    (band_cube_weight_continuous hs hw hw' (θ i)).2.mono
      (fun x hx => count_core_subset _ _ _ _ (hnext i hi (hdomain x hx)))
  have hdpos (x) (hx : x ∈ V) : 0 < D x :=
    lt_trans (show 0 < bandCutoff (δ (j+1)*M) from exp_pos _)
      (hx.2.resolve_left (Nat.succ_ne_zero _))
  have hdcont := (initial_radius_continuous hs hp).mono hV
  have hb' : ContinuousOn b V := by
    rcases hb with rfl|rfl
    · exact hχ.pow 2
    exact (hχ.pow 2).mul ((band_psi_smooth hf η _).continuousOn.comp hdcont
      (fun x hx => hdpos x hx))
  have hb₀ (x) (hx : x ∈ V) : 0 ≤ U (j+1) x * b x := by
    refine mul_nonneg (hwj _ (hcore hx)).le ?_
    rcases hb with rfl|rfl
    · exact sq_nonneg _
    exact mul_nonneg (sq_nonneg _) (exp_pos _).le
  have hq' (x) (hx : x ∈ V) : R⁻¹ ≤ h x ∧ h x ≤ R := by
    have hh := (hq x (mem_ball_zero_iff.mp (hp.1 (hV hx)).1) _ _
      (NormedSpace.norm_normalize (show x ≠ 0 from (hp.1 (hV hx)).2))
      (norm_gapBaseNormal hs (hV hx))).2.2
    exact ⟨hh.1,hh.2.1⟩
  obtain ⟨hh,hP⟩ := band_cube_continuous (g := q) he hG htarget hs hp (by
    intro x hx v n hv hn
    have h₀ := hq x hx v n hv hn
    exact ⟨h₀.1,h₀.2.2.2.2⟩)
  have hsumm := hsum' (t := t) (u := u) (s := s) hs (count_core_measurable hs hp M δ (j+1))
    hV hA' (fun x hx => (hdpos x hx).le) hdcont hb₀ hq' hcont hb' (hh.mono hV) (hP.mono hV)
    hzcont hH hE hτ hτ₀ hfinite htail hface hbound
  suffices hh' : IntegrableOn (W X) S μ ∧ IntegrableOn (W O) S μ ∧ IntegrableOn (W E) S μ ∧
      IntegrableOn (W r) S μ ∧
      √(I O) ≤ (1+z*c)*√(I X) + c*e*(1+√(I r)) ∧ I E ≤ (4*β+e)*I r + e by
    obtain ⟨h₁,h₂,h₃,h₄,ho,hm'⟩ := hh'
    rw [hβ] at hm'
    exact ⟨h₁,h₂,h₃,h₄,ho.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_right hz' hc.1.le) 1) (sqrt_nonneg _)) _),hm'⟩
  apply hsumm
  intro a ha hX hO hE' hr herr
  obtain ⟨o,ho,ho'⟩ := hcenter a ha
  subst a
  let p := bandIntermediate (δ (i+1)*M)
  let cube := bandCube p t u
  let D' := S ∩ {x | cube x = cube o}
  have hd' (x) (hx : x ∈ D') : x ∈ countInterior S M δ (j+1) := by
    have hxa : cube x = cube o := hx.2
    exact (hsel' x ⟨hx.1,show cube x ∈ s from hxa.symm ▸ ha⟩).1
  have ho₀ := hd' o ⟨ho,rfl⟩
  obtain ⟨ι,v,hv,B',R',hcover,hout⟩ := hgraph t u o ho₀ (fun x hx heq => hd' x ⟨hx,heq⟩)
  have hD (x) (hx : x ∈ countInterior S M δ (j+1)) : x ∈ V := by
    have hband := (band_interior_subset hs hp hx).1
    have hcut : 0 < bandCutoff (δ (j+1)*M) := exp_pos _
    exact ⟨hband,Or.inr (by linarith only [hcut,hx.2.resolve_left (Nat.succ_ne_zero _)])⟩
  obtain ⟨b',hb₁,hb₂⟩ : ∃ b' : E3 → ℝ,
      (b' = (fun _ => 1) ∨ b' = fun x => ψ (D x)) ∧
      ∀ x ∈ countInterior S M δ (j+1), w x = ‖x‖^(-2:ℝ) * b' x * U (j+1) x := by
    rcases hb with rfl|rfl
    · refine ⟨_,Or.inl rfl,?_⟩
      intro x hx
      simp only [w,indicator_of_mem (hD x hx),hχ₁ x hx,one_pow]
    refine ⟨_,Or.inr rfl,?_⟩
    intro x hx
    simp only [w,indicator_of_mem (hD x hx),hχ₁ x hx,one_pow,one_mul]
  obtain ⟨b₀,N₀,hb₀',hN₀,hoq,hwgt⟩ := hdensity ε (by
      intro l hli
      obtain ⟨_,hj₁⟩ := Finset.mem_Ico.mp hli
      obtain ⟨hw₁,hw₂⟩ := hreg l hj₁.le
      obtain ⟨h₁,h₂⟩ := hmoment l (Nat.le_of_lt_succ hj₁)
      exact ⟨hw₁,hw₂,hgrad l hj₁,(band_inverse_square hs hp hf hm hl hu hη.1
        (mul_nonneg (hd (l+1)).le hM) hw₁ hw₂ h₁ h₂).2.2⟩)
    (fun l hl' => (hnorm _ (Finset.mem_Ico.mp hl').2).le)
    (fun x hx => (hwj x (hcore (hD x hx))).le) hf hm hl hu ⟨hη.1,hη.2.le⟩
    (bandCutoff (δ (j+1+1)*M)/1000) b' hb₁ q (by
      intro x hx v' n hv' hn
      obtain ⟨h₁,h₂,h₃,_,h₄⟩ := hq x hx v' n hv' hn
      exact ⟨h₁,h₂,h₃,h₄⟩) w hb₂ t u o ho₀
  have hT : T ≤ 1 := by
    unfold T bandLength
    apply exp_le_one_iff.mpr
    have hd₀ := hd (i+1)
    linarith only [mul_nonneg hd₀.le hM]
  have hwide : 1 ≤ exp (c*(δ (i+1)*M))*G' := one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr (mul_nonneg hc.1.le (mul_nonneg (hd _).le hM))) hG'
  have ha₀ : 0 < cappedRadius S (‖o‖/100) o / 16384 :=
    div_pos (cappedRadius_pos hs (by have := ho₀.1.2.1;positivity) ho) (by norm_num)
  refine hline c hc.1 hc.2 (o := o) (p := p) (t := t) (u := u) (A := A') (W := U i)
    (Φ := Φ i) (Z := Z) (ν := ν) (X := X) (O := O) (E := E) (B' := B') (R := R')
    (m := w) (q := h) (H := log D₀) (L₀ := δ (i+1)*M) hs ha₀ ho₀.1.2.1 hv hcover
    hθi.1 hθi.2 (show 0 < T from exp_pos _) hT hb₀' hN₀ hoq ⟨hε'.le,hε''⟩ hξ.le
    hτξ hex rfl hwide ?_ ?_ ?_ hout hX hO hE' hr herr
  · intro x hx
    have hx' := hD _ (hd' _ hx)
    have hlow := (hphi' i hi (U i) hw hw' (hgrad i hij') (hmoment i hij).1 (hmoment i hij).2
      x (hdomain x hx') _ (Or.inl rfl)).2.1
    exact ⟨hlow,(hbound x hx').1.1,(hbound x hx').2⟩
  · intro x hx hx' y hy
    have hxa : cube x = cube o := hx.2
    exact (hinterior x ⟨hx.1,show cube x ∈ s from hxa.symm ▸ ha⟩ hx' y hy).trans hxa
  intro x hx
  exact hwgt x (hd' _ hx) hx.2 hv

end RemovableSingularityLean.Weights
