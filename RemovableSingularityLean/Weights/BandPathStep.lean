/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandStablePath
public import RemovableSingularityLean.Weights.BandPathMassChange
public import RemovableSingularityLean.Weights.BandShiftChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One induction step with the geometric endpoint estimates separated

§6. The remaining endpoint data are the differential
of the hit and the scaled logarithmic height gradient.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B₀" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B₀ \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_path_step (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ 1 κ) (hsup : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {U : Set E3} {W : E3 → ℝ}
      {θ c J ℓ b D H η γ : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {a : ℝ → E3 → ℝ},
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c → c ≤ 1 →
      let L := δ (i+1)*M
      let Φ := countPhi S W κ θ L J
      let d := relativeCurvatureRadius S (X 0)
      let f := fun t j => bandHit (p t) (n ∘ p t) (fun k => a k ∘ p t) j
      let Y := fun t => bandPatchY (p t) a (X t)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      (∀ t ∈ I, ∀ j ∈ s, |a j (X t)| ≤ bandIntermediate L) →
      DifferentiableOn ℝ X I → 0 < ℓ → ℓ ≤ 1/8 → γ ≤ 1 → 4*ℓ ≤ η →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      0 ≤ b → (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ b) →
      bandPathModulus S (countDomain S M δ i) (bandZ S W 0) γ η H →
      (∀ j ∈ s, ‖fderiv ℝ (f 0 j) (X 0) - fderiv ℝ (f 1 j) (X 1)‖ ≤ D * ℓ^γ) →
      (∀ j ∈ s, j ≠ 0 → d * ‖Y 0 j - Y 1 j‖ ≤ D * ℓ^γ) →
      let ρ := max (max 6 (H+6)) (max D (20*(4*(b+1)) + 2*(D*(4*(b+1)) + 2*(4*H*4^γ)) + 6))
      let F := countWeight U W Φ c
      d * ‖bandZ S F 0 (X 0) - bandZ S F 0 (X 1)‖ ≤
        (ρ + 3*c*(4*C*(4*(12*b+5+A))^2 + ρ) + 6)*ℓ^γ := by
  obtain ⟨C,A,hC,hA,h⟩ := band_stable_path hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hc hsup hn hone
  have hh := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  refine ⟨C,A,hC,hA,?_⟩
  intro δ hδ N
  filter_upwards [h hδ N,band_path_mass_change hs hp hh hδ N] with M hm hv
  intro i hi U W θ c J ℓ b D H η γ s X p n a hw hreg hθ hθ' hJ hc' hu L Φ d f Y
    hz hf ht hd hℓ hℓ' hγ hη hspeed hb hZ hold df dy ρ F
  have hmX : MapsTo X I (countDomain S M δ i) := by
    intro t h
    obtain ⟨hx,⟨_,h₀,_,_,hp'⟩,hmem,_⟩ := hf t h
    simpa only [bandPoint,(hp'.self_of_nhdsWithin hx.1.1).2.1,zero_mul,zero_smul,add_zero]
      using hmem 0 h₀
  have hr := (band_path_radial hs hp hf hd hℓ.le (by linarith only [hℓ']) hspeed).1
  have hd' : 0 ≤ d := div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have hl : ℓ ≤ 1 := by linarith only [hℓ']
  have hj : |θ| ≤ 1 := by rwa [abs_of_pos hθ]
  have hB (y) (hy : y ∈ countDomain S M δ i) :=
    band_shift_bound (β := 0) hs hy.1.1 hy.1.2.1 (by rwa [sub_zero]) (hZ _ hy)
  have hcθ : |(1-c)*θ - 0| ≤ 1 := by
    rw [sub_zero,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) hθ.le)]
    exact (mul_le_of_le_one_left hθ.le (sub_le_self 1 hc')).trans hθ'
  refine band_shift_change hd' hcθ hℓ hl hγ hr (hm i hi (ρ := ρ) hw hreg hθ hθ' hJ hc'
    hz hf ht hd hℓ (by linarith only [hℓ']) hγ hspeed hb hZ
    ((le_max_left _ _).trans (le_max_left _ _)) ?_ ?_ ?_)
  · intro j hj'
    exact (hv i hi hold hB hj hγ hη hf hd hℓ hℓ' hspeed j hj' (fun t h => ht t h j hj')
      (df j hj')).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  · intro j hj' hj₀
    exact (dy j hj' hj₀).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  have old := hold X hmX hd ℓ hℓ (by linarith only [hℓ,hη]) hspeed
  exact (band_shift_change hd' (β := θ) (by rwa [zero_sub,abs_neg]) hℓ hl hγ hr old).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))


end RemovableSingularityLean.Weights
