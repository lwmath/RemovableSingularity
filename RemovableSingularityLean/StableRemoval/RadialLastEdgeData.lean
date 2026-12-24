/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastContraction
public import RemovableSingularityLean.StableRemoval.RadialLastMultiplier
public import RemovableSingularityLean.StableRemoval.RadialLastEdge
import RemovableSingularityLean.Weights.BandSheetBound
import RemovableSingularityLean.Weights.BandRareLater
import RemovableSingularityLean.Weights.BandFrame
import RemovableSingularityLean.Weights.BandNeighbors
import RemovableSingularityLean.Weights.BandCubeGlobalEdge
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The corrected radial test at the stopping count

§7. Fix the tolerance and bandwidth using the final
moment bound. Once the number of steps is known the auxiliary
tolerances may also depend on the moments of the earlier weights.
Use the same fields from the physical edge equation in the cube
estimate and the last recurrence.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux Weights
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "μ" => radialMeasure

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem radial_last_edge_data (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S k₀ : Set E3} (hk₀ : IsCompact k₀) (hsub : k₀ ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ k₀) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k₀)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {n e : E3 → E3} (hcn : ContinuousOn n S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (n x))
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (he' : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪n x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed n x • (‖x‖ • tubeCross (n x) (e x)) = tubeCross (n x) x)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk' : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (heven : Function.Even k) {A ϑ η α β L K : ℝ} (hA : 0 ≤ A)
    (hϑ : 0 < ϑ) (ha : ϑ < α) (ha' : α ≤ 1) (hb : α < β)
    (hη : η ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (hK : 0 ≤ K) :
    let F := fun y w => chartIntegrand φ G (y,w)
    let d := relativeCurvatureRadius S
    let r := (ϑ/2)^3/(3*(β/α))
    let D := 2/L^2 * (K+1)
    (∀ y ∈ ball (0:E3) 1, ∀ v : E3, ‖v‖ = 1 →
      (L ≤ F y v ∧ F y v ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y v L⁻¹ ∧
      ∀ w : E3, ⟪v, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) v w w) →
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/6 ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
    ∀ {K₀ C' H' ε : ℝ}, 0 ≤ K₀ → 1 ≤ C' → 8 ≤ H' →
    0 ≤ ε → √(L⁻¹)*ε ≤ r → c < (1/1000)*η/8 →
    ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
    ∀ {j : ℕ}, (∀ l < j+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    bandExponent α c (j+1) ∈ Icc (ϑ/2) ϑ → ((j+1:ℕ):ℝ)*c ≤ log (2*α/ϑ) →
    ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → Monotone ψ → (∀ z, z ≤ -1 → ψ z = 0) →
    (∀ z, 0 ≤ z → ψ z = 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0:ℝ) τ₀, ∀ᶠ M : ℝ in atTop,
    let W := bandIterate S α ε M δ k J c
    let Φ := fun l => countPhi S (W l) k (bandExponent α c l) (δ (l+1)*M) J
    let Z := fun l => bandZ S (W l) (bandExponent α c l)
    let V := countCore S M δ (j+1)
    let B := fun l => bandMomentDensity S (W l) ψ η M δ l
    let U := countInterior S M δ
    0 < initialMass S α ε M →
    (∀ l < j+1, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) →
    (∀ l ≤ j+1, (∀ x ∈ countDomain S M δ l, 0 < W l x) ∧
      bandRegular E3 S (countDomain S M δ l) (W l)) →
    (∀ l < j+1, ∀ x ∈ countDomain S M δ l, d x * ‖Z l x‖ ≤ A) →
    (∀ l ≤ j, IntegrableOn (B l) (U l) μ ∧ (∫ x in U l, B l x ∂μ) ≤ K₀) →
    (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (W l) k α J c ψ η C' H' τ) →
    (∫ x in V, W (j+1) x ∂μ) = 1 →
    IntegrableOn (B (j+1)) (U (j+1)) μ → (∫ x in U (j+1), B (j+1) x ∂μ) ≤ K →
    ∃ (f : E3 → ℝ) (Γ : E3 → E3),
      (∃ J, LipschitzOnWith J f S) ∧ HasCompactSupport (S.domRestrict f) ∧
      (∫ x in S, f x^2 ∂μ) = 1 ∧
      (∫ x in S, f x^2 * d x^(-(2+η/2)) ∂μ) ≤ D ∧
      (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ bandExponent α c (j+1)^2) ∧
      (∀ x ∈ S, ⟪n x,Γ x⟫ = 0) ∧
      IntegrableOn (radialDefect S f Γ) S μ ∧
      (∫ x in S, radialDefect S f Γ x ∂μ) ≤ bandExponent α c (j+1)^14 ∧
      ∃ (hY : MemLp (radialWeighted F n (fun x => fluxOrientedFrame (n x) (e x)) f Γ) 2 ((μ).restrict S))
        (hX : MemLp (radialWeighted F n (fun x => fluxOrientedFrame (n x) (e x)) f (radialX F S n e)) 2 ((μ).restrict S)),
        ‖hY.toLp _ - bandExponent α c (j+1) • hX.toLp _‖ ≤ β * ‖hY.toLp _‖ + bandExponent α c (j+1)^3 := by
  intro F d r D hell
  have ha₀ := hϑ.trans ha
  have hϑ' := ha.le.trans ha'
  have hD : 0 ≤ D := by unfold D; positivity
  have hh : ∀ x z : E3, ∀ t : ℝ, F x (t • z) = |t| * F x z := chartIntegrand_smul φ hG
  have hf (x) (hx : x ∈ ball (0:E3) 1) (v : E3) (hv : v ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,v) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall hx)) hv
  obtain ⟨K₂,C,hK₂,hC,hcoef⟩ := radial_last_edge_coefficients he hG htarget
  obtain ⟨hpc,hP⟩ := hcoef hs hp
  obtain ⟨B₂,hB₂,hfield⟩ := band_sheet_bound hN hW he hG htarget hk₀ hsub hfin hball
    hs hp hstat hstable
  have h := band_neighbors hN hW he hG htarget hk₀ hsub hfin hball hs hp hstat hstable
  obtain ⟨hr,ζ,hζ,_,hline⟩ := radial_last_line_margin hϑ ha hb hD
  obtain ⟨C₁,H,_,hC₁,hH,_,hedge⟩ := band_cube_global_edge hN hW he hG htarget hk₀ hsub hfin
    hball hs hp hstat hstable hA hk hsup hk' hone
  obtain ⟨J₁,hJ₁,hcost⟩ := hline C₁ hC₁
  obtain ⟨J₂,hJ₂,hgeo⟩ := radial_last_cube_geometry hN hW he hG htarget hk₀ hsub hfin hball
    hs hp hstat hstable hk hsup hk' hone heven hA hϑ hϑ' hη hζ hL hell
  refine ⟨max J₁ J₂,hJ₁.trans (le_max_left _ _),?_⟩
  intro J hJ
  have hj := (le_max_right _ _).trans hJ
  have hJ' := hJ₂.trans hj
  obtain ⟨_,hfixed,hstop⟩ := hcost J ((le_max_left _ _).trans hJ)
  obtain ⟨t,ρ,ht,hρ,htol⟩ := radial_last_edge_budget (B := B₂) (C := C) hK₂.le hH hr hζ hD hfixed
  obtain ⟨c₀,hc₀,hc₁,hop⟩ := hgeo J hj
  refine ⟨c₀,hc₀,hc₁,?_⟩
  intro c hc K₀ C' H' ε hK₀ hC' hH' hε hε' hcη δ hd hstep j hθ hsθ hlog ψ hψ hmon hl hu
  let θ := bandExponent α c
  have hc' : c < 1 := (hc.2.trans hc₁).trans_lt (by norm_num)
  have hθ₀ := (half_pos hϑ).trans_le hsθ.1
  obtain ⟨hβ,hr'⟩ := hstop hlog hsθ.1
  obtain ⟨κ₀,hκ₀,hbud⟩ :=
    (radial_last_budget hL hD ha₀ ha' (ha₀.trans hb) (pow_pos hθ₀ 3)).2 hc.1.le hβ
  let κ := min κ₀ ρ
  have hκ : 0 < κ := lt_min hκ₀ hρ
  let ξ := min ρ (θ (j+1)^14)
  have hξ : 0 < ξ := lt_min hρ (by positivity)
  obtain ⟨τ₀,hτ₀,hcube⟩ := hop c hc (ε := ε) ha₀ ha' hK₀ hC' hH' hcη hd hstep hθ
    hψ hmon hl hu κ hκ
  refine ⟨min τ₀ (min (1/6) (L^2*ξ/16384)),lt_min hτ₀ (lt_min (by norm_num) (by positivity)),?_⟩
  intro τ hτ
  have hτ' : τ ≤ 1/6 := (hτ.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτξ : 16384*τ ≤ L^2*ξ := (le_div_iff₀' (by norm_num : (0:ℝ) < 16384)).mp
    ((hτ.2.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  have hcon := radial_last_contraction hL hh hf hell hs hp hcn hn he' hγ hme h hd hδ hA
    hk.continuous hsup hk' hone (zero_lt_one.trans_le hJ') ha₀ ha' hc.1.le hc' hζ.le hβ hκ₀
  have hm₀ : ∀ᶠ M : ℝ in atTop, exp (-M/2) ≤ θ (j+1)^2 := by
    filter_upwards [eventually_ge_atTop (-2*log (θ (j+1)^2))] with M hM
    exact (le_log_iff_exp_le (sq_pos_of_pos hθ₀)).mp (by linarith only [hM])
  filter_upwards [hcon,hcube τ ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩,
    hedge hd hδ (j+1) hρ,hfield hd (j+1),band_frame hs hp h hd hδ (j+1),htol,hm₀,
    eventually_ge_atTop (400*((j+1:ℕ):ℝ)+400)] with M hcon' hcub he₀ hfield' hfr htol' hrad hM
  intro W Φ Z V B U hm hnorm hreg hgrad hmoment hsteps hunit hiB hB
  have hM₀ : 0 ≤ M := le_trans (by positivity) hM
  have hVS : V ⊆ S := fun _ hx => hx.1.1
  have hv := count_core_measurable hs hp M δ (j+1)
  have hW' := hreg (j+1) le_rfl
  obtain ⟨χ,hχ,hχ',hχ₁,hz,hml,hmu,hlip,hcomp,hradius,hf₂,hip,hp',hΓ,hiE,hE⟩ :=
    radial_last_band hL hf hell hs hp hcn hn he' hγ hψ hmon hl hu ⟨hη.1,hη.2.le⟩
      (mul_nonneg (hd _).le hM₀) hM (le_trans (by norm_num) hH') (by linarith only [hτ'])
      hτξ (hsteps j (Nat.lt_succ_self _)) hunit hW'.2 hiB hB ⟨hθ₀,hsθ.2.trans hϑ'⟩
  let m := ∫ x in S, χ x^2 * W (j+1) x * exp (θ (j+1) * radialG F n e x) ∂μ
  let f := radialLastTest F n e (W (j+1)) χ (θ (j+1)) (√m)⁻¹
  let Γ := radialGamma F S n e (W (j+1)) (θ (j+1))
  let T := fun x => f x^2*d x^(-2:ℝ)
  let M₂ := ∫ x in V, T x ∂μ
  have hfc : ContinuousOn f S := hlip.choose_spec.continuousOn
  obtain ⟨hiT,hT⟩ := radial_last_inverse_square hs hp hVS hfc (half_pos hη.1).le hip
  have hM₂ : M₂ ≤ D := hT.trans hp'
  have hm₂ : 0 ≤ M₂ := setIntegral_nonneg hv fun _ _ => mul_nonneg (sq_nonneg _)
    (rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  have hχ₂ (x) (hx : x ∈ V) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχ' x (hVS hx)).1]
    exact (hχ' x (hVS hx)).2
  have hcub' := hcub hm hnorm hreg hgrad hmoment hsteps hcn hn he' hγ χ
    (hχ.continuousOn.mono hVS) hχ₂ hχ₁ hml hmu
  have hΓc : ContinuousOn Γ V := radial_last_edge_gamma hs hp hcn
    (radial_G_c1 hL hf hell hs hp.1 hcn hn he' hγ) hW'.1 hW'.2
  have hzero (x) (hx : x ∈ S) (hx' : x ∉ V) : f =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [hz x hx hx'] with y hy
    simp [f,radialLastTest,hy]
  refine ⟨f,Γ,hlip,hcomp,hf₂,hp',fun x hx hh' => (hradius x hx hh').trans hrad,
    hΓ,hiE,hE.trans (min_le_right _ _),?_⟩
  have hfinish := hcon' (r := r) hnorm hreg hgrad hz hfc hcomp hiT hε hm hf₂ hr.le
  have hbudget := hbud hr' (hε'.trans hr') hM₂
  refine (hfinish ?_).imp fun _ h' => h'.imp fun _ h'' => h''.trans (add_le_add le_rfl hbudget)
  intro i hi
  have hw := hreg i hi.le
  have hi' := Finset.mem_range.mpr hi
  have hθi := (half_pos hϑ).trans_le (hθ i hi).1
  let I := countDomain S M δ (i+1)
  have hvI : V ⊆ I := fun _ hx =>
    (band_rare_nesting hd hδ hM₀ hi hx.1 (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  obtain ⟨H₁,A₁,w,_,q,u,b,hH₁,hA₁,hw',_,hq,_,_,hval,d₁,hres,_,hint,htest⟩ :=
    he₀ i hi' (W i) (θ i) hθi (hθ i hi).2 hw.1 hw.2 (hgrad i hi) hJ'
  obtain ⟨hiZ,hiO,hiY,_,hop',hmix,hrare⟩ := hcub' i hi H₁ w hH₁ hw' (by
    intro x hx p v s a ha'
    have h' := hval x hx p v s a ha'
    exact ⟨h'.1,h'.2.2.1⟩)
  have hfields (x) (hx : x ∈ V) :
      let P := joP F (x,gapBaseNormal S x x)
      P (A₁ x) (A₁ x) ≤ q x ∧ q x ∈ Icc (0:ℝ) (K₂*B₂^2/d x^2) ∧ u x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨p,v,s,a,hfr'⟩ := hfr i hi' x (hvI hx)
    obtain ⟨_,_,_,_,_,ha₁,_,_,hq',hu',_⟩ := hval x (hvI hx) p v s a hfr'
    have h' := hP x (hVS hx)
    rw [ha₁,hq',hu']
    exact radial_last_edge_fields hs (hvI hx) h'.1 (hh x) hw.1 hk.continuous hsup hk' hone
      (zero_lt_one.trans_le hJ') hθi hB₂.le hK₂.le hfr' h'.2.1
      (hfield' i hi' x (hvI hx) p v s a hfr')
  obtain ⟨hiD,hiR,hDR⟩ := radial_last_edge (t := t) (F := F)
    hs hp (fun x hx => (hP x hx).1) (fun x _ => hh x)
    hv hlip hcomp hzero hradius hf₂ hΓc hA₁ hq ht hK₂.le hC.le hH
    hvI (hpc.mono hVS) (fun x hx => (hP x (hVS hx)).2.1) hfields
    (fun x hx => (hP x (hVS hx)).2.2) hres hint htest hiE hE hiT hiY hmix hrare
  have hbound := htol' (κ := κ) ⟨hκ,min_le_right _ _⟩ (show ξ ≤ ρ from min_le_left _ _)
    (le_refl ρ) hm₂ hM₂
  have hle : κ ≤ κ₀ := min_le_left _ _
  refine ⟨H₁,A₁,q,?_,hiZ,hiO,hiD,hiR,?_,?_,hDR.trans (add_le_add le_rfl hbound)⟩
  · intro x hx p v s a ha'
    obtain ⟨_,_,_,_,h₁,h₂,_,_,h₃,_,_⟩ := hval x (hvI hx) p v s a ha'
    exact ⟨h₁,h₂,h₃⟩
  · exact hop'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hc.1.le) (add_nonneg zero_le_one (sqrt_nonneg _))))
  exact hrare.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hκ.le hle 2))

end RemovableSingularityLean.StableRemoval
