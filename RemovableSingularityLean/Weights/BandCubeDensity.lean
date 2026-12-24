/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterPrefix
public import RemovableSingularityLean.Weights.BandCubeJacobian
public import RemovableSingularityLean.Weights.BandCubeProfile
import Mathlib.Tactic.Ring
public import RemovableSingularityLean.Weights.BandRareLater
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two densities on each vertical fiber

§6. Include the graph area in the physical density and
the planar scale squared in the frozen one. At the faces of the cube
there is only an upper estimate, with the full exponential loss.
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

theorem band_cube_density (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hi : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {F : Set E3} (hF : IsCompact F) (hsub : F ⊆ φ.target)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖/20) ⊆ P₀ ∩ F)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    {k : ℝ → ℝ} (hk : Continuous k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {α c ϑ B K J ξ : ℝ} (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hj : 0 < J) (hξ : 0 < ξ) {i j : ℕ} (hij : i < j)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12))
    (hθ : ∀ l < j, bandExponent α c l ∈ Icc (ϑ/2) 1) :
    ∀ᶠ M : ℝ in atTop, ∀ ε : ℝ,
      let U := bandIterate S α ε M δ k J c
      let Φ := fun l => countPhi S (U l) k (bandExponent α c l) (δ (l+1)*M) J
      let Z := fun l => countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c
      let T := fun z => ∑ l ∈ Finset.Ico (i+1) j, Φ l z
      let V := {x ∈ S ∩ countBand M j | bandCutoff (δ j*M) ≤ relativeCurvatureRadius S x}
      let p := bandIntermediate (δ (i+1)*M)
      (∀ l ∈ Finset.Ico (i+1) j,
        (∀ x ∈ countDomain S M δ l, 0 < U l x) ∧
        bandRegular E3 S (countDomain S M δ l) (U l) ∧
        (∀ x ∈ countDomain S M δ l,
          relativeCurvatureRadius S x * ‖bandZ S (U l) (bandExponent α c l) x‖ ≤ B) ∧
        (∫⁻ z in countInterior S M δ l, ENNReal.ofReal
          (U l z * relativeCurvatureRadius S z ^ (-2 : ℝ)) ∂radialMeasure) ≤ ENNReal.ofReal K) →
      ∀ t u, ∀ y ∈ V, ∀ x ∈ V, bandCube p t u x = bandCube p t u y →
        ∀ {f : ℝ → ℝ} {η : ℝ}, ContDiff ℝ ∞ f → Monotone f →
        (∀ z, z ≤ -1 → f z = 0) → (∀ z, 0 ≤ z → f z = 1) → η ∈ Ioc (0:ℝ) 1 →
        ∀ (s : ℝ) (P : E3 → ℝ),
        P = (fun _ => 1) ∨ P = (fun z => bandPsi f η s (relativeCurvatureRadius S z)) →
        ∀ {e : E3} {a D : ℝ} {ι : Plane →ₗᵢ[ℝ] E3} {w : ℝ → Plane → ℝ},
        bandCommonList S y e a D ι w →
        ∀ r ∈ bandAtoms S y e D, ∀ z ∈ ball (0:Plane) 1,
        let X := fun q => y + a • (ι q + w r q • e)
        X z = x → ‖fderiv ℝ (w r) z‖^2 ≤ ξ → 0 ≤ U j x →
        ∀ v : ℝ,
        let G := fun b : E3 => ‖b‖ ^ (-2 : ℝ) * P b
        let W := U i x * exp (c*v) * ((∏ l ∈ Finset.Ico i j, Z l) * exp (c*T y))
        let μ := joArea X z * (G x * U j x)
        let ν := a^2 * (G y * W)
        (|v - Φ i x| ≤ ξ → μ ≤ ν * exp (4*ξ) ∧ ν ≤ μ * exp (3*ξ)) ∧
        ∀ C : ℝ, -C ≤ Φ i x → v ≤ δ (i+1)*M →
          ν ≤ μ * exp (c*(δ (i+1)*M)) * exp (c*C + 2*ξ) := by
  have hd' (l) (hl : 1 ≤ l) := (hstep l hl).trans (min_le_left _ _)
  filter_upwards [band_later_prefix he hi hG hF hsub hball hs hp hstat hstable h hd hk hsup
    hnn hone hϑ hϑ' hc hB hK hj hξ hij hstep hθ,band_cube_profile h hd hd' hij hξ] with M hW hP
  intro ε U Φ Z T V p hU t u y hy x hx heq f η hf hm hl hr hη s P hprof e a D ι w hlist r hr'
    z hz X _hX hdw hpos v G W μ ν
  have hg (b : E3) : 0 ≤ G b := by
    have H : 0 ≤ P b := by
      rcases hprof with rfl|rfl
      · exact zero_le_one
      exact (exp_pos _).le
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) H
  have hxy : G x ≤ G y * exp ξ := (hP t u x hx y hy heq.symm).2 hf hm hl hr hη s P hprof
  have hyx : G y ≤ G x * exp ξ := (hP t u y hy x hx heq).2 hf hm hl hr hη s P hprof
  have hJ := band_cube_jacobian hlist hr' hz (le_refl _)
  have hJ' : joArea X z ≤ a^2 * exp ξ := hJ.2.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hdw,add_one_le_exp ξ]) (sq_nonneg _))
  have h₀ : a^2 ≤ joArea X z := hJ.1
  have hu {b : ℝ} (hb : W ≤ U j x * exp b) : ν ≤ μ * exp (ξ+b) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (hg y))
      (sq_nonneg a)) ?_
    have hbound := mul_le_mul h₀ (mul_le_mul_of_nonneg_right hyx
      (mul_nonneg hpos (exp_pos b).le)) (mul_nonneg (hg y) (mul_nonneg hpos (exp_pos b).le))
      ((sq_nonneg _).trans h₀)
    refine hbound.trans_eq ?_
    unfold μ
    rw [exp_add]
    ring
  obtain ⟨hh,hface⟩ := (hW ε hU t u y hy x hx heq).2 v hpos
  constructor
  · intro hv
    obtain ⟨hlo,hup⟩ := hh hv
    have hw : U j x ≤ W * exp (2*ξ) := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hlo
      exact hlo
    refine ⟨?_,by rw [show 3*ξ = ξ+2*ξ by ring];exact hu hup⟩
    refine (mul_le_mul hJ' (mul_le_mul hxy hw hpos (mul_nonneg (hg y) (exp_pos _).le))
      (mul_nonneg (hg x) hpos) (by positivity)).trans_eq ?_
    unfold ν
    rw [show 4*ξ = ξ+ξ+2*ξ by ring,exp_add,exp_add]
    ring
  intro C hC hv
  have hface' : W ≤ U j x * exp (c*(δ (i+1)*M) + (c*C+ξ)) := by
    rw [exp_add,← mul_assoc]
    exact hface C hC hv
  refine (hu hface').trans_eq ?_
  rw [mul_assoc μ (exp _) _,← exp_add,
    show ξ + (c*(δ (i+1)*M) + (c*C+ξ)) = c*(δ (i+1)*M) + (c*C+2*ξ) by ring]

end RemovableSingularityLean.Weights
