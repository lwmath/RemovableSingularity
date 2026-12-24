/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeDensity
public import RemovableSingularityLean.Weights.BandCubeFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The weight of the actual retained graph

§6. The cutoff is one throughout the retained
cube. The normalizer and later counts are frozen at its center,
together with the extra even factor. Only the bound for the
count at the preceding level is needed on the strip.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature Real
open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem band_weight_core {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {j : ℕ} {x : E3}
    (hj : 0 < j) (hx : x ∈ countInterior S M δ j) :
    x ∈ S ∩ countBand M j ∧ bandCutoff (δ j*M) < relativeCurvatureRadius S x := by
  obtain ⟨⟨hs,hx,h₁,h₂⟩,hc⟩ := hx
  have hh := hc.resolve_left hj.ne'
  have h : 0 < bandCutoff (δ j*M) := exp_pos _
  refine ⟨⟨hs,hx,?_,?_⟩,?_⟩ <;> linarith only [h₁,h₂,h,hh]

theorem band_cube_weight (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hi : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {F : Set E3} (hF : IsCompact F) (hsub : F ⊆ φ.target)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖/20) ⊆ P₀ ∩ F)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    {k : ℝ → ℝ} (hk : Continuous k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {α c ϑ B K J ξ R : ℝ} (hR : 1 ≤ R) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hj : 0 < J) (hξ : 0 < ξ) {i j : ℕ} (hij : i < j)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12))
    (hθ : ∀ l < j, bandExponent α c l ∈ Icc (ϑ/2) 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ ξ ∧ ∀ᶠ M : ℝ in atTop, ∀ ε : ℝ,
      let U := bandIterate S α ε M δ k J c
      let Φ := fun l => countPhi S (U l) k (bandExponent α c l) (δ (l+1)*M) J
      let Z := fun l => countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c
      let p := bandIntermediate (δ (i+1)*M)
      (∀ l ∈ Finset.Ico (i+1) j,
        (∀ x ∈ countDomain S M δ l, 0 < U l x) ∧
        bandRegular E3 S (countDomain S M δ l) (U l) ∧
        (∀ x ∈ countDomain S M δ l,
          relativeCurvatureRadius S x * ‖bandZ S (U l) (bandExponent α c l) x‖ ≤ B) ∧
        (∫⁻ z in countInterior S M δ l, ENNReal.ofReal
          (U l z * relativeCurvatureRadius S z ^ (-2 : ℝ)) ∂radialMeasure) ≤ ENNReal.ofReal K) →
      (∀ l ∈ Finset.Ico i j, 0 ≤ Z l) →
      (∀ x ∈ countInterior S M δ j, 0 ≤ U j x) →
      ∀ {f : ℝ → ℝ} {η : ℝ}, ContDiff ℝ ∞ f → Monotone f →
      (∀ z, z ≤ -1 → f z = 0) → (∀ z, 0 ≤ z → f z = 1) → η ∈ Ioc (0:ℝ) 1 →
      ∀ (s : ℝ) (P : E3 → ℝ),
      P = (fun _ => 1) ∨ P = (fun z => bandPsi f η s (relativeCurvatureRadius S z)) →
      ∀ (g : E3 × E3 × E3 → ℝ),
      (∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
        ContDiffAt ℝ 1 g (x,v,n) ∧ ‖fderiv ℝ g (x,v,n)‖ ≤ R ∧
          R⁻¹ ≤ g (x,v,n) ∧ g (x,v,-n) = g (x,v,n)) →
      let q := fun x => g (x,‖x‖⁻¹ • x,gapBaseNormal S x x)
      ∀ (w : E3 → ℝ), (∀ x ∈ countInterior S M δ j, w x = ‖x‖ ^ (-2 : ℝ) * P x * U j x) →
      ∀ t u, ∀ o ∈ countInterior S M δ j,
      ∃ b N : ℝ, 0 ≤ b ∧ 0 ≤ N ∧ 0 ≤ q o ∧
      ∀ x ∈ countInterior S M δ j, bandCube p t u x = bandCube p t u o →
      ∀ {e : E3} {a D : ℝ} {ι : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ},
      bandCommonList S o e a D ι v →
      ∀ r ∈ bandAtoms S o e D, ∀ y ∈ ball (0:Plane) 1,
      let X := fun z => o + a • (ι z + v r z • e)
      let μ := joArea X y * w x
      X y = x → ‖fderiv ℝ (v r) y‖^2 ≤ τ →
      (‖gapBaseNormal S x x-gapBaseNormal S o o‖ < τ ∨
        ‖-gapBaseNormal S x x-gapBaseNormal S o o‖ < τ) →
      0 ≤ μ ∧ 0 ≤ q x ∧ q o ≤ q x * exp ξ ∧ q x ≤ q o * exp ξ ∧
      ∀ z : ℝ,
        let ν := a^2 * (b * (U i x * exp (c*z) * N))
        (|z - Φ i x| ≤ ξ → μ ≤ ν * exp (4*ξ) ∧ ν ≤ μ * exp (3*ξ)) ∧
        ∀ C : ℝ, -C ≤ Φ i x → z ≤ δ (i+1)*M →
          ν ≤ μ * exp (c*(δ (i+1)*M)) * exp (c*C + 2*ξ) := by
  have hr := zero_lt_one.trans_le hR
  let τ := min ξ (min (1/2) (R⁻¹*ξ/(R*4)))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ ξ := min_le_left _ _
  have ht₁ := (min_le_right ξ (min (1/2) (R⁻¹*ξ/(R*4)))).trans (min_le_left _ _)
  have ht₂ : R*4*τ ≤ R⁻¹*ξ :=
    (le_div_iff₀' (by positivity : 0 < R*4)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_,_,hlim⟩ := band_scale_limits (δ' := 0) (c := 0) (hd (i+1)) zero_lt_one
    (by norm_num : (1:ℝ)/2 < 1) (by norm_num) (by norm_num)
  have hlim' : Tendsto (fun M => bandIntermediate (δ (i+1)*M)) atTop (𝓝 0) := by
    simpa using hlim
  have hsml := (hlim'.const_mul (4*exp 1)).eventually
    (gt_mem_nhds (by simpa using ht : 4*exp 1*0 < τ))
  refine ⟨τ,ht,ht',?_⟩
  filter_upwards [band_cube_density he hi hG hF hsub hball hs hp hstat hstable h hd hk hsup
    hnn hone hϑ hϑ' hc hB hK hj hξ hij hstep hθ,hsml] with M hdens hsmall
  intro ε U Φ Z p hU hZ hpos f η hf hm hl hu hη s P hP g hg q w hw t u o ho
  let T := fun z => ∑ l ∈ Finset.Ico (i+1) j, Φ l z
  have hcore (x) (hx : x ∈ countInterior S M δ j) := band_weight_core (Nat.zero_lt_of_lt hij) hx
  have hv (x) (hx : x ∈ countInterior S M δ j) :
      x ∈ {y ∈ S ∩ countBand M j | bandCutoff (δ j*M) ≤ relativeCurvatureRadius S y} :=
    ⟨(hcore x hx).1,(hcore x hx).2.le⟩
  have hprof (x : E3) : 0 ≤ ‖x‖^(-2:ℝ)*P x := by
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    rcases hP with rfl|rfl
    · exact zero_le_one
    exact (exp_pos _).le
  have hpoint (x) (hx : x ∈ countInterior S M δ j) : ‖x‖ < 1 :=
    mem_ball_zero_iff.mp (hp.1 hx.1.1).1
  have hp' : 0 < p := by unfold p; rw [band_intermediate];exact exp_pos _
  have hq (x) (hx : x ∈ countInterior S M δ j) (heq : bandCube p t u x = bandCube p t u o)
      (hdir : ‖gapBaseNormal S x x-gapBaseNormal S o o‖ < τ ∨
        ‖-gapBaseNormal S x x-gapBaseNormal S o o‖ < τ) :=
    band_cube_factor hr.le (inv_pos.mpr hr) hξ hg ht₁ ht₂ hp' hsmall.le ho.1.2.1 hx.1.2.1
      (hpoint _ ho) (hpoint _ hx) heq (norm_gapBaseNormal hs ho.1.1) (norm_gapBaseNormal hs hx.1.1)
      (hdir.imp (fun a => a.le) (fun a => a.le))
  refine ⟨‖o‖^(-2:ℝ)*P o,(∏ l ∈ Finset.Ico i j, Z l)*exp (c*T o),hprof o,
    mul_nonneg (Finset.prod_nonneg hZ) (exp_pos _).le,
    (hq o ho rfl (Or.inl (by rw [sub_self,norm_zero];exact ht))).1.le,?_⟩
  intro x hx heq e a D ι v hv' r hr' y hy X μ he' hslope hdir
  obtain ⟨_,hqx,hoq,hqo⟩ := hq x hx heq hdir
  have hμ : 0 ≤ μ := by
    unfold μ
    rw [hw x hx]
    exact mul_nonneg ((sq_nonneg _).trans (band_cube_jacobian hv' hr' hy (le_refl _)).1)
      (mul_nonneg (hprof x) (hpos x hx))
  refine ⟨hμ,hqx.le,hoq,hqo,?_⟩
  unfold μ
  rw [hw x hx]
  exact hdens ε hU t u o (hv o ho) x (hv x hx) heq hf hm hl hu hη s P hP hv' r hr' y hy
    he' (hslope.trans ht') (hpos x hx)

end RemovableSingularityLean.Weights
