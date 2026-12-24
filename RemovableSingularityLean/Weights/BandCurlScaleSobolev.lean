/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleChart
import RemovableSingularityLean.Weights.BandHeightProductHit
import RemovableSingularityLean.Weights.BandLabelAverageLip
import Mathlib.Analysis.Calculus.Deriv.Abs
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.NormNum

/-!
# Local weak first derivatives for every noncentral label

§7. Take exponent four in the weak Hessian estimate
for the normal lift, and use the exact same graph to differentiate
the projected logarithmic field with its actual moving weight.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem band_curl_scale_sobolev (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) → ∀ m : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range m,
    ∀ c ∈ countDomain S M δ (i+1), ∀ p n A a, bandFrame S M δ i c p n A a →
    ∀ t ∈ A, t ≠ 0 →
    let d := cappedRadius S (‖c‖ / 100) c / 16384
    0 < d ∧ ∃ (e : E3) (j : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧ tubeWallUnit S c e d j u ∧
      u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
      ∀ {W : E3 → ℝ}, (∀ y ∈ countDomain S M δ i, 0 < W y) →
      bandRegular E3 S (countDomain S M δ i) W →
      ∀ {κ : ℝ → ℝ}, Continuous κ → Integrable κ → ∀ θ : ℝ,
      let T := bandLength (δ (i+1)*M)
      let w := bandLabelAverage A W p n a κ θ T t
      let F := bandHeightField S (bandHeight p a t) w
      let Y := fun z => c + d • (j z + u z • e)
      ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1/2 ∧
        ∀ L : Plane → Cov, (∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 L x) →
        ∀ k : Fin 2, ∃ g : Plane → ℝ, nhWeakDisk r 4 (b k) (fun x => L x (F (Y x))) g := by
  intro δ hd m
  have hh := band_height_product_hit hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
    (show (1:ℝ) < 4 by norm_num) hd m zero_lt_one
  filter_upwards [hh] with M h
  intro i hi c hc p n A a hf t ht ht₀ d
  obtain ⟨hd',e,j,u,H,B₂,hunit,hj,hu,hu₀,hdu,hH,hB,hgerm,_⟩ :=
    h i hi c hc p n A a hf t ht ht₀
  refine ⟨hd',e,j,u,hunit,hj,hu,hu₀,hdu,?_⟩
  intro W hw hr κ hκ hint θ T w F Y
  have ht' : 0 < T := Real.exp_pos _
  have hl := band_label_average_lip hf hw hr ht ht₀ hκ hint θ ht'
  have ha := (hf.2.2.2.2.2.2.2.2.2.1 t ht).trans_ne ht₀
  have hc' : ContDiffAt ℝ 1 (bandHeight p a t) c :=
    ((hf.2.2.2.2.2.2.2.2.2.2.2.1 t ht).1.abs ha).mul
      (hf.2.1.norm ℝ (by rw [hf.1]; exact norm_pos_iff.mp hc.1.2.1))
  rw [show ENNReal.ofReal (4:ℝ) = 4 by norm_num] at hB
  exact band_curl_scale_chart hs hd' hunit hj hu hu₀ hf hl hc' (by norm_num : (1:ℝ≥0∞) ≤ 4)
    hH hB hgerm

end RemovableSingularityLean.Weights
