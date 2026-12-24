/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleRegular
public import RemovableSingularityLean.Weights.BandCurlScaleApprox
public import RemovableSingularityLean.Weights.BandCurlScaleJoint
public import RemovableSingularityLean.Weights.BandMomentDerivativePhysical
public import RemovableSingularityLean.Weights.BandRareLater
import RemovableSingularityLean.OrderedLine.PerturbEdgePath
import RemovableSingularityLean.OrderedLine.PerturbScaling
import RemovableSingularityLean.LocalGeometry.ChartBounds
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The selected height field on each annulus

§7. Use one field from the physical weak equations in
the compactly supported Lipschitz tests and in the derivative estimate.
The extension for the radial estimates agrees with it on the closure
of the active set. The cell equation uses the negative divergence.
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

theorem band_moment_selected_physical (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    ∃ C₀ K₀ r₀ : ℝ, 0 < C₀ ∧ 0 < K₀ ∧ 0 < r₀ ∧ ∀ {B : ℝ}, 0 ≤ B →
    ∃ C U₁ V₁ : ℝ, 0 < C ∧ 0 ≤ U₁ ∧ 0 ≤ V₁ ∧
    ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) → (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ 1/4) →
    ∀ m : ℕ, ∀ᶠ M : ℝ in atTop, ∀ j ≤ m, ∀ i ≤ j,
    ∀ {W : E3 → ℝ}, (∀ x ∈ countDomain S M δ i, 0 < W x) →
    bandRegular E3 S (countDomain S M δ i) W →
    ∀ {κ : ℝ → ℝ} {J₀ θ : ℝ}, Continuous κ → Function.support κ ⊆ Icc (-1) 1 →
    (∀ v, 0 ≤ κ v) → (∫ v, κ v = 1) → 0 < J₀ → 0 < θ →
    let I := countDomain S M δ (i+1)
    let I₀ := countCore S M δ (j+1)
    let T₀ := bandLength (δ (i+1)*M)
    let g := scaledKernel κ (δ (i+1)*M) J₀
    ∀ {Yb : E3 → E3} {square mass u : E3 → ℝ},
    Measurable square → Measurable mass → Measurable u →
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let P := joP F (x,ν x)
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let av := fun D : ℝ → ℝ => ∫ u, bandA g θ s 0 b m T₀ D u ∂biasMeasure
      Yb x = (∫ u, bandA g θ s 0 b m T₀ Y u ∂biasMeasure) ∧
      square x = av (fun y => P (Y y) (Y y)) ∧ mass x = av (fun _ => 1)) →
    let V₀ := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Yb x)
    ∀ {d₀ E q : E3 → ℝ} {K₁ C₁ J₁ : ℝ}, 0 ≤ K₁ → 0 ≤ C₁ → 0 ≤ J₁ →
    (∀ x ∈ I, 0 ≤ u x ∧ u x ≤ K₁ / (D x)^2) →
    (∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
      higherLocalTest S O 1 d₀ 0 (bandHeightFlux F S V₀) 0) →
    (∀ A ⊆ I, IsCompact A → IntegrableOn d₀ A μ) →
    (∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
      let f := fun x => ψ x * d₀ x
      let z := fun x => ⟪fluxIntrinsicTensor F S x (V₀ x),gapBaseGradient S ψ x⟫
      IntegrableOn f I μ ∧ IntegrableOn z I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, z x ∂μ) ∧
      ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x) →
    Measurable E →
    (∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (e : E3 → ℝ), IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
      (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
        (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
      IntegrableOn e (S ∩ O) μ ∧ higherLocalTest S O 1 e 0 (bandCurlFlux n V₀) 0 ∧
      ∀ᵐ x ∂(μ).restrict (S ∩ O), E x = |e x|) →
    ContinuousOn q S → (∀ x ∈ S, -C₁ ≤ q x ∧ q x ≤ C₁*(1+gapBaseCurvature S x^2)) →
    (∀ R : ℝ, ∀ {T : Set E3}, embedded_surface T → ∀ y ∈ T, R • y ∈ S →
      let P := joP (fun z => F ((0:E3) + R • z)) (y,gapBaseNormal T y y)
      (∀ v, 0 ≤ P v v ∧ P v v ≤ J₁*‖v‖^2) ∧ ∀ v w, P v w = P w v) →
    (∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ ∀ᵐ x ∂(μ).restrict I₀,
      |‖x‖^2*d₀ x-square x-mass x*(‖x‖^2*q x)-u x| ≤ L₁/(D x)^2 ∧
      |‖x‖^2*E x| ≤ L₂/(D x)^2) →
    ContinuousOn V₀ I ∧ (∀ x ∈ I, ⟪ν x,V₀ x⟫ = 0) ∧
    ∀ {P : Set E3} {R H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {τ : E3 → ℝ → ℝ}
      {ξ : E3 → E3} {χ f : E3 → ℝ},
    R ∈ Ioc (0:ℝ) 1 → d ∈ Ioc (0:ℝ) r₀ → d ≤ 1/4096 → 0 < k →
    let O := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let X := fun y : E3 => R • y
    let T := {y : E3 | R • y ∈ S} ∩ O
    let active := {y ∈ T | f y ≠ 0}
    let U₀ := T ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let s := fluxRadius T P d k
    let Y₀ := fun y : E3 => R • V₀ (R • y)
    let Z₀ := fun y => svAreaFactor • fluxIntrinsicTensor J T y (Y₀ y)
    let P' := fun y => joP J (y,gapBaseNormal T y y)
    let a := fun y => (R/‖X y‖)^2*square (X y)
    let d' := fun y => R^2*d₀ (X y)
    IsOpen O → embedded_surface T → proper_in T O → stationary (N := E3) J T O →
    FluxTurnSelection T V K H d k P A τ →
    ContinuousOn ξ T → (∀ y ∈ T, euclideanUnitNormal T y (ξ y)) →
    LocallyLipschitzOn T f → (∀ y ∈ T, f y ≠ 0 → closedBall y (30*d) ⊆ V) →
    (∀ y ∈ T, f y ≠ 0 → χ y ≠ 0) →
    (∀ y ∈ closure {z ∈ T | χ z ≠ 0}, y ∈ T ∧ X y ∈ I₀) →
    (∀ x ∈ I₀, T.indicator χ (R⁻¹ • x) ≠ 0 →
      s (R⁻¹ • x) ≤ B*(‖x‖/R)*relativeCurvatureRadius S x) →
    let A₁ := fun y => f y^2*a y
    let E₁ := fun y => f y^2*(s y^2*((d' y)^2+(R^2 * E (X y))^2))
    let W₁ := fluxOrdinaryEnergy T f
    IntegrableOn (fun y => (f y/s y)^2) T μ → IntegrableOn W₁ T μ →
    let Q := fun y => mass (X y)*(R^2*q (X y))
    let U₂ := fun y => (R/‖X y‖)^2*u (X y)
    let w := fun y => R^2*E (X y)
    let r := fun y => d' y - a y - Q y - U₂ y
    let H₁ := fun y => f y^2*(C₁+|r y|)
    let L := fun y => f y^2*(|r y|+s y^2*|r y|^2)
    let L' := fun y => f y^2*(|w y|+s y^2*|w y|^2)
    let D₀ := fun y => -d' y
    U₀ ⊆ T ∧ MeasurableSet U₀ ∧ (∀ y ∈ U₀, U₀ ∈ 𝓝[T] y) ∧
    (∀ y ∈ T, y ∉ U₀ → f =ᶠ[𝓝[T] y] fun _ => 0) ∧
    ContinuousOn Y₀ U₀ ∧ ContinuousOn Z₀ U₀ ∧ (∀ y ∈ T, ⟪gapBaseNormal T y y,Y₀ y⟫ = 0) ∧
    (∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ U₀) → HasCompactSupport (U₀.domRestrict ψ) →
      let v := fun y => ψ y * (-D₀ y)
      let g := fun y => ⟪fluxIntrinsicTensor J T y (Y₀ y),gapBaseGradient T ψ y⟫
      IntegrableOn v U₀ μ ∧ IntegrableOn g U₀ μ ∧ (∫ y in U₀, v y ∂μ) = (∫ y in U₀, g y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict U₀, DifferentiableWithinAt ℝ ψ T y) ∧
    (∀ y, -D₀ y = a y + Q y + U₂ y + r y) ∧
    (∀ y ∈ U₀, (∀ v, 0 ≤ P' y v v) ∧
      (∀ v, P' y v (Y₀ y) = P' y (Y₀ y) v) ∧ P' y (Y₀ y) (Y₀ y) ≤ a y) ∧
    IntegrableOn A₁ T μ ∧ IntegrableOn L T μ ∧ IntegrableOn L' T μ ∧
    (∀ y ∈ T, f y ≠ 0 → -C₁ ≤ Q y ∧ 0 ≤ U₂ y) ∧
    IntegrableOn H₁ T μ ∧ (∫ y in T, H₁ y ∂μ) ≤ C₁ * (∫ y in T, W₁ y ∂μ) + ∫ y in T, L y ∂μ ∧
    (∫ y in T, H₁ y ∂μ) ≤ C₁ * (∫ y in T, f y^2 ∂μ) + ∫ y in T, L y ∂μ ∧
    (∫ y in T, E₁ y ∂μ) ≤ 4*((K₀*(B*C₀)^2)*(∫ y in T, A₁ y ∂μ) +
      (2*B^2*C₁)*C₁*(∫ y in T, W₁ y ∂μ) +
      B^2*K₁*(J₁*(∫ y in T, W₁ y ∂μ) + ∫ y in T, H₁ y ∂μ) + ∫ y in T, L y ∂μ) +
      ∫ y in T, L' y ∂μ ∧
    ∃ (Y : E3 → E3) (D₁ : E3 → ℝ), EqOn Y Y₀ (closure active) ∧
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor J T y (Y y)
    let G := fun y => f y^2*(‖Z y‖^2+s y^2*D₁ y^2)
    (∀ y ∈ active, ⟪gapBaseNormal T y y,Y y⟫ = 0 ∧ P' y (Y y) (Y y) ≤ a y ∧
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
  intro F D ν
  obtain ⟨C₀,K₀,hC₀,hK₀,hregular⟩ :=
    band_curl_scale_regular hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨l,_,hl,_,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  have hh := chartIntegrand_smul φ hG
  have hf (x) (hx : x ∈ ball (0:E3) 1) (n) (hn : n ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,n) :=
    contDiffAt_chartIntegrand hc hi hG (htarget (ball_subset_closedBall hx)) hn
  obtain ⟨r₀,hr₀,hphysical⟩ := band_moment_derivative_physical (F := F) hl
    (fun x hx n hn => (hb x (ball_subset_closedBall hx) n hn).1.1) hh hf
    (fun x hx n hn w hw =>
      ((hb x (ball_subset_closedBall hx) n hn).2.2 w hw).trans_eq
        (chart_vertical_hessian ((hf x hx n (norm_ne_zero_iff.mp
          (hn.trans_ne one_ne_zero))).of_le (by decide)) w w).symm)
  refine ⟨C₀,K₀,r₀,hC₀,hK₀,hr₀,?_⟩
  intro B hB
  obtain ⟨C,U₁,V₁,hC,hU₁,hV₁,hder⟩ := hphysical (C₀ := C₀) (K₀ := K₀) hB
  refine ⟨C,U₁,V₁,hC,hU₁,hV₁,?_⟩
  intro δ hd hstep m
  filter_upwards [hregular hd hstep (m+1),eventually_ge_atTop (0:ℝ),
    band_curl_scale_approx hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable hd hstep (m+1)]
    with M hreg hM happ'
  intro j hj i hi' W hw hw' κ J₀ θ hκ hsup hn hone hJ₀ hθ I I₀ T₀ g
    Yb square mass u ha hmass hmu hval V₀ d₀ E q K₁ C₁ J₁ hK₁ hC₁ hJ₁
    hu hdiv hint htest hE hcurl hq hq' hP hres
  obtain ⟨L₁,L₂,_,_,hr⟩ := hres
  have hi₀ := Finset.mem_range.mpr (Nat.lt_succ_of_le (hi'.trans hj))
  have hI : I₀ ⊆ I := fun _ hx =>
    (band_rare_nesting hd hstep hM (Nat.lt_succ_of_le hi') hx.1
      (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  have hx (x) (hx : x ∈ I) : 0 < ‖x‖ ∧ 0 < D x :=
    ⟨hx.1.2.1,lt_trans (div_pos (exp_pos _) (by norm_num)) (hx.2.resolve_left (Nat.succ_ne_zero _))⟩
  let L₀ := δ (i+1)*M
  have hgc := continuous_scaledKernel hκ L₀ J₀
  have hgs := scaledKernel_support hsup hJ₀ L₀
  have hgi : Integrable g :=
    hgc.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hgs)
  have hgu : Function.support g ⊆ Iic (L₀+J₀) := fun _ h' => (hgs h').2
  have hg1 : ∫ t, g t = 1 := (integral_scaledKernel hJ₀ κ L₀).trans hone
  have hg₀ := scaledKernel_nonneg hn hJ₀ L₀
  obtain ⟨hcont,hscale⟩ := hreg i hi₀ hw hw' hgc hgi hgu hg1 hθ hg₀
    (Y₀ := Yb) (square := square) (mass := mass) hval
  refine ⟨hcont,?_,?_⟩
  · intro x h
    simp [V₀,ν,svProj,inner_sub_right,inner_smul_right,norm_gapBaseNormal hs h.1.1]
  intro P R H d k A τ ξ χ f hR hd' hsmall hk O V K' X T active U₀ J s Y₀ Z₀ P' a d'
    ho ht ht' hstat' hsel hξ hunit hlip hsupp hχ hcl hs' A₁ E₁ W₁ hif hiW
    Q U₂ w r H₁ L L' D₀
  have hloc := happ' i hi₀ hw hw' hgc hgi hgu hg1 hθ hg₀ (Y₀ := Yb)
    (fun x h p n t a hfr => (hval x h p n t a hfr).1) hR.1
  obtain ⟨hY,hZ,hsize⟩ := hscale hR.1 ht
  obtain ⟨hm,hopen,htan,hweak,htest'⟩ := band_curl_scale_joint (M := M) (δ := δ) (i := i)
    (F := F) (Y₀ := Yb) (d := d₀) (E := E) hs hp hR.1 ht hh hdiv hint htest hcurl
  have hP' (y) (hy : y ∈ T) := hP R ht y hy hy.1
  refine ⟨inter_subset_left,hm,hopen,?_,hY,hZ,fun y hy => (htan y hy).2,?_,?_,?_,?_⟩
  · intro y hy hy'
    have h : y ∉ closure {z ∈ T | χ z ≠ 0} := fun h => hy' ⟨hy,hI (hcl y h).2⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h)] with z hz hz'
    exact Classical.byContradiction fun hf' => hz' (subset_closure ⟨hz,hχ z hz hf'⟩)
  · intro ψ hψ hcomp
    simp only [D₀,neg_neg]
    exact htest' ψ hψ hcomp
  · intro y
    simp only [D₀,neg_neg,r]
    ring
  · intro y hy
    exact ⟨fun v => ((hP' y hy.1).1 v).1,fun v => (hP' y hy.1).2 v _,(hsize y hy).1⟩
  exact hder (I := I) (I₀ := I₀) (W := V₀) (d₀ := d₀) (E := E) (square := square)
    (mass := mass) (χ := χ) (f := f) hs hp hI hR hd' hsmall hk ho ht ht' hstat' hsel
    hξ hunit hlip hsupp hχ hcl hs' hopen (fun y hy => (htan y hy).2) hweak hY hZ hsize
    hloc (q := q) (u := u) hK₁ hC₁ hJ₁ (fun _ h => h.1.1) hx hE ha hmass hmu
    hq hq' hu hP' hm hint hr htest' hif hiW

end RemovableSingularityLean.Weights
