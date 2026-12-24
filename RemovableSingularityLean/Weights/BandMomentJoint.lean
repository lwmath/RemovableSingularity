/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentMaximum
import RemovableSingularityLean.Weights.BandSheetBound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# A single field for all recurrence and residual estimates

§7. Fix the two approximation tolerances before
the bandwidth. Intersect the eventual estimates for the finite
iteration before selecting the maximal energy at each step.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "μ" => surfaceMeasure E3

private theorem band_moment_joint_finite {m : ℕ} {p : ℝ → ℝ → ℕ → Prop}
    (h : ∀ j ≤ m, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ M : ℝ in atTop, p τ M j) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ M : ℝ in atTop, ∀ j ≤ m, p τ M j := by
  filter_upwards [(Finset.eventually_all (Finset.range (m+1))).mpr fun i hi =>
    h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] with τ hτ
  filter_upwards [(Finset.eventually_all _).mpr hτ] with M hM j hj
  exact hM j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem band_moment_joint (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    ∃ K₀ L₀ : ℝ, 0 ≤ K₀ ∧ 0 < L₀ ∧
    (∀ x ∈ S, ‖joP F (x,ν x)‖ ≤ L₀ ∧ ∀ w, ⟪ν x,w⟫ = 0 → 0 ≤ joP F (x,ν x) w w) ∧
    ∀ {k : ℝ → ℝ}, ContDiff ℝ 1 k →
    Function.support k ⊆ Icc (-1) 1 → (∀ v, 0 ≤ k v) → (∫ v, k v = 1) →
    Function.Even k → ∀ {A ϑ : ℝ}, 0 ≤ A →
    0 < ϑ → ϑ ≤ 1 → ∀ {η t A₀ ζ v : ℝ}, η ∈ Ioo (0:ℝ) 1 →
    0 < t → 0 < A₀ → 0 < ζ → 0 < v →
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/6 ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
    ∀ {α K₁ C' H' ε : ℝ}, 0 < α → α ≤ 1 → 0 ≤ K₁ → 1 ≤ C' → 8 ≤ H' →
    c < (1/1000)*η/8 → ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
    ∀ m : ℕ, (∀ l < m+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Monotone f → (∀ z, z ≤ -1 → f z = 0) →
    (∀ z, 0 ≤ z → f z = 1) →
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ M : ℝ in atTop, ∀ j ≤ m,
    let U := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let Φ := fun l => countPhi S (U l) k (θ l) (δ (l+1)*M) J
    let Z := fun l => bandZ S (U l) (θ l)
    let V := countCore S M δ (j+1)
    let t₀ := bandCutoff (δ (j+1+1)*M)/1000
    let ψ := bandPsi f η t₀
    0 < initialMass S α ε M →
    (∀ l < j+1, 0 < countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c) →
    (∀ l ≤ j+1, (∀ x ∈ countDomain S M δ l, 0 < U l x) ∧
      bandRegular E3 S (countDomain S M δ l) (U l)) →
    (∀ l ≤ j+1, ∀ x ∈ countDomain S M δ l, D x * ‖Z l x‖ ≤ A) →
    (∀ l ≤ j, IntegrableOn (bandMomentDensity S (U l) f η M δ l)
        (countInterior S M δ l) radialMeasure ∧
      (∫ x in countInterior S M δ l, bandMomentDensity S (U l) f η M δ l x ∂radialMeasure) ≤ K₁) →
    (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c f η C' H' τ) →
    IntegrableOn (U (j+1)) V radialMeasure →
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    ∀ {B : Finset ℕ} {O : ℕ → Set E3} {R : ℕ → ℝ} {w h s : ℕ → E3 → ℝ},
    let a := fun n (x : E3) => (R n)⁻¹ • x
    let u := fun n x => (O n).indicator (h n) (a n x)
    let z := fun n y => h n y * √(w n y * ψ (s n y))
    let X := fun l x => χ x^2*U (j+1) x*ψ (D x)*⟪fluxIntrinsicTensor F S x (Z l x),Z l x⟫
    let r := fun l => √(∫ x in V, X l x ∂radialMeasure)
    let G' := fun n => bandAnnularMomentDensity (U (j+1)) (u n) (s n ∘ a n) f η t₀ (R n)
    let m' := ∑ n ∈ B, ∫ x in V, G' n x ∂radialMeasure
    (∀ n ∈ B, 0 < R n ∧ MeasurableSet (O n) ∧ (∀ y ∈ O n, R n • y ∉ V → h n y = 0) ∧
      (∀ x ∈ V, u n x ≠ 0 → w n (a n x) = U (j+1) x) ∧
      AEStronglyMeasurable (z n) ((μ).restrict (O n)) ∧
      IntegrableOn (fun y => (z n y/s n y)^2) (O n) μ ∧ IntegrableOn (G' n) V radialMeasure) →
    (∀ x ∈ V, χ x^2 = ∑ n ∈ B, u n x^2) →
    (∀ x ∈ V, ∀ n ∈ B, u n x ≠ 0 → 0 < s n (a n x) ∧
      s n (a n x) ≤ A₀*(‖x‖/R n)*D x ∧ |log (D x)-log (s n (a n x))| ≤ A₀) →
    (∀ l ≤ j+1, IntegrableOn (X l) V radialMeasure) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ((m+1:ℕ)*c*ρ)^2 ≤ v*η^2*m' + 1 ∧
    ∃ i ≤ j, let I := countDomain S M δ (i+1)
    let T := bandLength (δ (i+1)*M)
    let g := scaledKernel k (δ (i+1)*M) J
    ∃ (Y₀ : E3 → E3) (square mass B₀ : E3 → ℝ),
    Measurable square ∧ Measurable mass ∧ Measurable B₀ ∧
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let P := joP F (x,ν x)
      let b := fun y => a y x
      let m := fun y => bandMass (U i) (p x) (n x) (b y)
      let av := fun D : ℝ → ℝ => ∫ u, bandA g (θ i) s 0 b m T D u ∂biasMeasure
      Y₀ x = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
      square x = av (fun y => P (Y y) (Y y)) ∧ mass x = av (fun _ => 1)) ∧
    let A₁ := fun n (y : E3) => z n y^2 * ((R n/‖R n • y‖)^2 * square (R n • y))
    let Q := ∑ n ∈ B, ∫ y in O n, A₁ n y ∂μ
    0 ≤ Q ∧ (∀ l < j+1, r (l+1) ≤ (1+c*ζ)*r l + c*θ l * (exp (A₀*η) * √Q) + c*ρ) ∧
    let V₀ := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    ∃ d : E3 → ℝ, (∀ x ∈ I, 0 ≤ B₀ x ∧ B₀ x ≤ K₀ / (D x)^2) ∧
      (∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        higherLocalTest S O 1 d 0 (bandHeightFlux F S V₀) 0) ∧
      (∀ A ⊆ I, IsCompact A → IntegrableOn d A μ) ∧
      (∀ ψ : E3 → ℝ, (∃ C, LipschitzOnWith C ψ I) → HasCompactSupport (I.domRestrict ψ) →
        let f := fun x => ψ x * d x
        let z := fun x => ⟪fluxIntrinsicTensor F S x (V₀ x),gapBaseGradient S ψ x⟫
        IntegrableOn f I μ ∧ IntegrableOn z I μ ∧ (∫ x in I, f x ∂μ) = (∫ x in I, z x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict I, DifferentiableWithinAt ℝ ψ S x) ∧
    ∃ E : E3 → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧ LocallyIntegrableOn E I μ ∧
      (∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (d : E3 → ℝ), IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
          (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
        IntegrableOn d (S ∩ O) μ ∧ higherLocalTest S O 1 d 0 (bandCurlFlux n V₀) 0 ∧
        ∀ᵐ x ∂(μ).restrict (S ∩ O), E x = |d x|) ∧
    ∀ q : E3 → ℝ, (∀ x ∈ V, ∃ E : Fin 2 → E3, Orthonormal ℝ E ∧
      (∀ j, ⟪ν x,E j⟫ = 0) ∧
      q x = joQ F (x,ν x) E (fun j => gapTangentialShape S (gapBaseNormal S x) x (E j))) →
    (∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ ∀ᵐ x ∂(μ).restrict V,
      |‖x‖^2 * d x - square x - mass x*(‖x‖^2 * q x) - B₀ x| ≤ L₁/(D x)^2 ∧ |‖x‖^2 * E x| ≤ L₂/(D x)^2) ∧
    let r₂ := fun n (y : E3) =>
      let x := R n • y
      R n^2 * d x - (R n/‖x‖)^2 * square x - mass x*(R n^2 * q x) - (R n/‖x‖)^2 * B₀ x
    let v₂ := fun n y => |r₂ n y| + s n y^2*|r₂ n y|^2
    let r₃ := fun n (y : E3) => R n^2 * E (R n • y)
    let v₃ := fun n y => |r₃ n y| + s n y^2*|r₃ n y|^2
    (∀ n ∈ B, IntegrableOn (fun y => z n y^2 * v₂ n y) (O n) μ ∧
      IntegrableOn (fun y => z n y^2 * v₃ n y) (O n) μ) →
    (∑ n ∈ B, ∫ y in O n, z n y^2 * v₂ n y ∂μ) ≤ t/2*η^2*m' + 1 ∧
    (∑ n ∈ B, ∫ y in O n, z n y^2 * v₃ n y ∂μ) ≤ t/2*η^2*m' + 1 := by
  intro F D ν
  obtain ⟨K₀,hK₀,hcurl⟩ :=
    band_curl_joint hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  obtain ⟨L₀,hL₀,hP⟩ := band_moment_z_tensor he hG htarget
  obtain ⟨K₂,hK₂,hP'⟩ := band_switch_tensor he hG htarget
  obtain ⟨B₂,hB₂,hfield⟩ :=
    band_sheet_bound hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hn := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  refine ⟨K₀,L₀,hK₀,hL₀,hP hs hp,?_⟩
  intro k hk hsup hk₀ hone heven A ϑ hA hϑ hϑ' η t A₀ ζ v hη ht hA₀ hζ hv
  obtain ⟨J₁,hJ₁,h₁⟩ := hcurl hk hsup hk₀ hone heven hA hϑ hϑ' hη ht hA₀
  obtain ⟨J₂,_,h₂⟩ :=
    band_moment_z_count hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hk hsup hk₀ hone heven hA hϑ hϑ' hη hζ hA₀ hv hL₀.le
  refine ⟨max J₁ J₂,hJ₁.trans (le_max_left _ _),?_⟩
  intro J hJ
  have hJ' : 0 < J := zero_lt_one.trans_le (hJ₁.trans ((le_max_left _ _).trans hJ))
  obtain ⟨c₁,hc₁,hc₁',hd₁⟩ := h₁ J ((le_max_left _ _).trans hJ)
  obtain ⟨c₂,hc₂,_,hd₂⟩ := h₂ J ((le_max_right _ _).trans hJ)
  refine ⟨min c₁ c₂,lt_min hc₁ hc₂,(min_le_left _ _).trans hc₁',?_⟩
  intro c hc α K₁ C' H' ε hα hα' hK₁ hC' hH' hcη δ hd hstep m hθ f hf hm hl hu
  obtain ⟨τ₁,hτ₁,hcurl'⟩ := hd₁ c ⟨hc.1,hc.2.trans (min_le_left _ _)⟩ (ε := ε)
    hα hα' hK₁ hC' hH' hcη hd hstep m hθ hf hm hl hu
  refine band_moment_joint_finite ?_
  intro j hj
  have hθ' (l) (hl : l < j+1) := hθ l (hl.trans_le (Nat.succ_le_succ hj))
  obtain ⟨τ₂,hτ₂,hz⟩ := hd₂ c ⟨hc.1,hc.2.trans (min_le_right _ _)⟩ (ε := ε)
    hα hα' hK₁ hC' hH' hcη hd hstep (Nat.lt_succ_of_le hj) hθ' hf hm hl hu
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  filter_upwards [Ioc_mem_nhdsGT hτ₁,Ioc_mem_nhdsGT hτ₂] with τ ht₁ ht₂
  filter_upwards [hcurl' τ ht₁,hz τ ht₂,band_frame hs hp hn hd hδ (j+1),
    hfield hd (j+1),eventually_ge_atTop (0:ℝ)] with M hcur hz' hfr hfi hM
  intro U θ Φ Z V t₀ ψ hmass hnorm hreg hgrad hmoment hcost hiU χ hχ hχ' hχ''
    B O R w h s a u z X r G' m' hdata hpart hcmp
  have ha (n) (hn' : n ∈ B) := hdata n hn'
  obtain ⟨hiX,ρ,hρ,hρ',hrec⟩ := hz' hmass hnorm hreg hgrad hmoment hcost hiU
    (fun x hx => hP hs hp x (count_core_subset S M δ (j+1) hx).1.1)
    χ hχ hχ' hχ'' (B := B) (u := u) (s := fun n => s n ∘ a n) (R := R)
    hpart hcmp (fun n hn' => (ha n hn').2.2.2.2.2.2)
  have hc₀ (i : ℕ) (hi : i ≤ j) :=
    hcur j hj i hi hmass hnorm hreg (fun l h => hgrad l h.le) hmoment hcost
  choose! H Y₀ mixed curl square mass B₀ hH hY hm' hc' hsq hmass' hB₀ hval hrest using hc₀
  have hP₀ (x) (hx : x ∈ V) := hP' x (ball_subset_closedBall
    (hp.1 (count_core_subset S M δ (j+1) hx).1.1).1) _ (norm_gapBaseNormal hs
      (count_core_subset S M δ (j+1) hx).1.1)
  obtain ⟨i,hi,hb,_,_,_,hstep'⟩ := band_moment_maximum
    (F := F) (J := J) (A₀ := A₀) (c := c) (ζ := ζ) (ρ := ρ) (r := r) (θ := θ)
    (η := η) (U := U) (Y₀ := Y₀) (mass := mass) (curl := curl) (B₀ := B₀)
    (N := B) (O := O) (R := R) (χ := h) (s := s) (w := w) (ψ := ψ)
    hs hp hd hδ hM hk.continuous hsup hk₀ hone hJ'
    (fun l h => lt_of_lt_of_le (half_pos hϑ) (hθ' l h).1)
    hB₂.le hK₂.le (fun _ => (exp_pos _).le) (fun l h => (hreg l h).1)
    hfr hfi hH hm' hsq (fun n hn' => (ha n hn').1) (fun n hn' => (ha n hn').2.1)
    hP₀ (fun n hn' => (ha n hn').2.2.1) (fun n hn' => (ha n hn').2.2.2.1)
    (fun x hx n hn' hu' => ⟨(hcmp x hx n hn' hu').1,(hcmp x hx n hn' hu').2.1⟩)
    (fun n hn' => (ha n hn').2.2.2.2.1) (fun n hn' => (ha n hn').2.2.2.2.2.1)
    hval hrec
  obtain ⟨d,hB,hloc,hid,_,hlip,_,E,hE,hE₀,hiE,heq,herr⟩ := hrest i hi
  refine ⟨hiX,ρ,hρ,hρ',i,hi,Y₀ i,square i,mass i,B₀ i,hsq i hi,hmass' i hi,hB₀ i hi,
    ?_,hb,hstep',d,hB,hloc,hid,hlip,E,hE,hE₀,hiE,heq,?_⟩
  · intro x hx p n s' a' hframe
    obtain ⟨_,_,_,_,_,h₆,_,_,h₉,h₁₀,_⟩ := hval i hi x hx p n s' a' hframe
    exact ⟨h₆,h₉,h₁₀⟩
  intro q hq
  obtain ⟨hbad,hres⟩ := herr χ hχ hχ' hχ'' q hq
  refine ⟨hbad,?_⟩
  intro r₂ v₂ r₃ v₃ hres'
  obtain ⟨h₁',h₂',_⟩ := hres (N := B) (O := O) (R := R) (w := w) (h := h) (s := s)
    (fun n hn' => ⟨(ha n hn').1,(ha n hn').2.1,(ha n hn').2.2.1,(ha n hn').2.2.2.1,
      (hres' n hn').1,(hres' n hn').2,(ha n hn').2.2.2.2.2.2⟩) hpart hcmp
  exact ⟨h₁',h₂'⟩

end RemovableSingularityLean.Weights
