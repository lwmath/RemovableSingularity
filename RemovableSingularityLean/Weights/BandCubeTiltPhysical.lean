/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeTilt
public import RemovableSingularityLean.Weights.BandCubePhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Physical comparisons on a cube at the common normalization

§6. The normalization at the center of the normal ray
is used twice for the edge pairing. The horizontal displacement is
controlled by the product of the tilt and height estimates, including
at vertical atoms in the part of the cube near its faces.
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

theorem band_cube_tilt_physical (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hi : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {K : Set E3} (hK : IsCompact K) (hsub : K ⊆ φ.target)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (h : bandNeighbors S) {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B₀ d ξ ℓ ε : ℝ}, 1 ≤ B₀ → 0 < d → 0 < ξ → 0 < ℓ →
    ε ∈ Ioc (0:ℝ) (1/2) →
    ∀ᶠ M : ℝ in atTop,
    let p := bandIntermediate (d*M)
    let L := 8*B₀*(2*exp 1*p)
    ∀ (t : ℝ) (u : Fin 3 → ℝ) (c : E3), c ∈ S ∩ initialBand M 0 →
      bandCutoff (d*M) ≤ relativeCurvatureRadius S c →
      let e := gapBaseNormal S c c
      let a := cappedRadius S (‖c‖/100) c / 16384
      let D := relativeCurvatureRadius S
      ∀ {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ} (hv : bandCommonList S c e a L j v),
      (∀ z ∈ S, bandCube p t u z = bandCube p t u c →
        ∃ i ∈ bandAtoms S c e L, |i| ≤ L/8 ∧
          ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v i y • e) = z) →
      ∀ y : Plane,
      let X := fun i => c + a • (j y + v i y • e)
      let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (X i) = bandCube p t u c)
      (∀ i ∈ I, X i ∈ S ∧ 0 < ‖X i‖ ∧ ‖X i-c‖ < ξ ∧
        ‖fderiv ℝ (v i) y‖^2 ≤ ξ ∧
        (‖gapBaseNormal S (X i) (X i)-e‖ < ξ ∨ ‖-gapBaseNormal S (X i) (X i)-e‖ < ξ) ∧
        D c / 2 ≤ D (X i) ∧ D (X i) ≤ 2*D c ∧
        ∀ r ∈ I, D (X i) ≤ 2*D (X r)) ∧
      ∀ {δ : ℕ → ℝ} {l : ℕ} {W : E3 → ℝ} {θ A γ η H J A₀ C₀ A' : ℝ},
      (∀ z ∈ S, bandCube p t u z = bandCube p t u c → z ∈ countInterior S M δ l) →
      (∀ z ∈ countDomain S M δ l, 0 < W z) →
      bandRegular E3 S (countDomain S M δ l) W →
      (∀ z ∈ countDomain S M δ l, D z * ‖bandZ S W θ z‖ ≤ A) →
      bandPathModulus S (countDomain S M δ l) (bandZ S W θ) γ η H →
      ℓ ≤ η → 2*ℓ ≤ 1/16384 → 8*(A+1)*ℓ ≤ ε → H*ℓ^γ ≤ ε →
      0 ≤ A → 0 ≤ A₀ → 0 ≤ C₀ → 0 < A' →
      ∀ (B R : E3 →L[ℝ] E3), 2*‖B‖*max 1 A ≤ A' → ‖R‖*A₀ ≤ A' →
      ∀ (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J),
      ∀ r, ∀ hr : r ∈ I,
      let x := X r
      let L₀ := δ (l+1)*M
      let T := bandLength L₀
      let z := fun i => a*v i y/‖c‖
      let m := (W ∘ X) ∘ Function.invFunOn z (I : Set ℝ)
      let Z := bandZ S W θ
      let V := (fun i => B (Z (X i))) ∘ Function.invFunOn z (I : Set ℝ)
      let g := scaledKernel k L₀ J
      ∀ {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ},
      let Y := fun v => bandRaise x (bandHeightForm P h x v)
      bandFrame S M δ l x P n s h →
      (∀ v, ‖x-v‖ ≤ 2*T*‖x‖ → bandCube p t u v = bandCube p t u c) →
      (∀ i ∈ s, i ≠ 0 → D x * ‖Y i‖ ≤ A₀) →
      (∀ i ∈ s, ∀ j ∈ s, 0 < i*j → |i| < |j| →
        D x * ‖Y j - Y i‖ ≤ C₀ * min 1 |log (|i|/|j|)|) →
      ∃ (hm : ∀ z' ∈ I.image z, 0 < m z') (U : ℝ → E3),
        let F := logAverage hm (Finset.mem_image_of_mem z hr) hθ
          (WithTop.coe_pos.mpr (show 0 < T from exp_pos _)) (continuous_scaledKernel hk.continuous L₀ J)
          (scaledKernel_support hsup (zero_lt_one.trans_le hJ) L₀)
        let w₀ := bandMass W x (n x)
        let Z₀ := fun t => B (Z (bandPoint x (n x) t))
        (∀ i ∈ I.image z, D x*‖U i‖ ≤ A₀) ∧
        (∀ i ∈ I.image z, ∀ j ∈ I.image z, (z r < i ∧ z r < j) ∨ (i < z r ∧ j < z r) →
          D x*‖U i - U j‖ ≤ 3*C₀ * |log (|i-z r| / |j-z r|)|) ∧
        |F - countPhi S W k θ L₀ J x| ≤ C*ε ∧
        D x/A' * ‖interiorAverage (I.image z) m g θ T V (z r) -
          interiorAverage s w₀ g θ T Z₀ 0‖ ≤ C*ε ∧
        (D x/A' * (D x/A')) * |edgeAverage (I.image z) m g θ T (fun _ _ i => R (U i)) V (z r) -
          edgeAverage s w₀ g θ T (fun _ _ i => R (Y i)) Z₀ 0| ≤ C*ε := by
  obtain ⟨C,hC,hphys⟩ := band_cube_physical hk hsup hk₀ hone
  refine ⟨C,hC,?_⟩
  intro B₀ d ξ ℓ ε hB₀ hd hξ hℓ hε
  filter_upwards [band_cube_tilt he hi hG hK hsub hs hp hstat hstable hball h hB₀ hd
    (lt_min hξ hε.1) hℓ] with M hM
  intro p L t u c hc hcut e a D j v hv hcover y X I
  obtain ⟨hp',hsmall,q,_,hq,hq',hqε,H⟩ := hM
  obtain ⟨hgeom,hcenter⟩ := H t u c hc hcut hv y
  have hξ' := min_le_left ξ ε
  constructor
  · intro i hi'
    obtain ⟨_,hx,hn,hdist,hslope,hdir,hD⟩ := hgeom i hi'
    refine ⟨hx,hn,hdist.trans_le hξ',hslope.trans hξ',
      hdir.imp (fun h => h.trans_le hξ') (fun h => h.trans_le hξ'),hD.1,hD.2,?_⟩
    intro r hr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hshift⟩ := hcenter r hr
    exact (hshift i hi').2.1
  intro δ l W θ A γ η H₀ J A₀ C₀ A' hdom hw hreg hZ hm hη hsm hmass hosc hA ha₀ hc₀
    hA' B R hB hR hθ hθ' hJ r hr x L₀ T z m Z V g P n s h₀ Y hf hint hY hY'
  obtain ⟨hy,hx,hx₀,_⟩ := hgeom r hr
  have hr₀ := hv.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp hr).1
  obtain ⟨w,b,τ,hn,_,_,_,hn',ht,hmono,hgap,hhit,hshift⟩ := hcenter r hr
  let N := j w + b • e
  have hnormal := hf.2.2.2.2.2.2.1.self_of_nhds
  rw [hf.1] at hnormal
  change N = gapBaseNormal S x x ∨ N = -gapBaseNormal S x x at hn'
  obtain ⟨σ,hσ,hσ'⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ N = σ • n x := by
    rcases hn' with h₁|h₁ <;> rcases hnormal with h₂|h₂
    · exact ⟨1,by norm_num,by rw [h₁,h₂,one_smul]⟩
    · exact ⟨-1,by norm_num,by rw [h₁,h₂,neg_one_smul]⟩
    · exact ⟨-1,by norm_num,by rw [h₁,h₂,neg_one_smul]⟩
    exact ⟨1,by norm_num,by rw [h₁,h₂,neg_neg,one_smul]⟩
  have ha : 0 < a := div_pos (cappedRadius_pos hs (by have := hc.2.1;positivity) hc.1)
    (by norm_num)
  have hD : 0 < D x := div_pos (cappedRadius_pos hs (by positivity) hx) hx₀
  have hα : 0 < D x / A' := div_pos hD hA'
  have hβ : D x/A'*‖B‖*max 1 A ≤ D x/2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hA' zero_lt_two]
    linarith only [mul_le_mul_of_nonneg_left hB hD.le]
  have hR' : D x/A'*‖R‖*A₀ ≤ D x := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hA']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hR hD.le
  have hI (i) (hi' : i ∈ I) : X i ∈ countInterior S M δ l ∧
      D x/A'*‖B‖*max 1 A ≤ D (X i) ∧
      3*a*(|τ i| * ‖w‖) ≤ ℓ*cappedRadius S (‖X i‖/100) (X i) := by
    obtain ⟨h₁,_,h₂⟩ := hshift i hi'
    exact ⟨hdom _ (hgeom i hi').2.1 (Finset.mem_filter.mp hi').2,hβ.trans h₁,h₂⟩
  obtain ⟨_,hm',U,hu⟩ := hphys (p := p) (t := t) (u := u) (w := w) (b := b) (τ := τ)
    (σ := σ) (q := q) (P := P) (n := n) (s := s) (h := h₀) hs hp hw hreg hZ hm ha hv
    hcover hc.2.1 hp' hsmall hy hr₀ ht hmono hq hq' (hqε.trans (min_le_right _ _)) hgap
    hℓ hη hsm hmass hosc hε hA ha₀ hc₀ hα hα B R hθ hθ' hJ hx₀ hn hσ hσ' hf hint
    hhit hI hR' hY hY'
  exact ⟨hm',U,hu⟩

end RemovableSingularityLean.Weights
