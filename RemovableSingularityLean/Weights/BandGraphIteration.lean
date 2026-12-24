/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathIteration
public import RemovableSingularityLean.Weights.BandGraphModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform Hölder estimate on the actual successive domains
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

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_graph_iteration (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {κ : ℝ → ℝ} (hc : ContDiff ℝ 1 κ) (hsup : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1)
    {α c J B : ℝ} (ε : ℝ) (ha : 0 < α) (ha' : α ≤ 1) (hJ : 1 ≤ J) (hB : 0 ≤ B)
    (hc' : c ∈ Ico (0:ℝ) 1) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1/4) (L : ℕ) :
    ∀ i ≤ L, ∃ η H : ℝ, 0 < η ∧ 0 < H ∧ ∀ᶠ M : ℝ in atTop,
      let W := bandIterate S α ε M δ κ J c
      let Φ := fun l => countPhi S (W l) κ (bandExponent α c l) (δ (l+1)*M) J
      0 < initialMass S α ε M →
      (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) →
      (∀ l ≤ i, ∀ z ∈ countDomain S M δ l,
        relativeCurvatureRadius S z * ‖bandZ S (W l) (bandExponent α c l) z‖ ≤ B) →
      let Z := bandZ S (W i) (bandExponent α c i)
      bandPathModulus S (countDomain S M δ i) Z γ η H ∧
      ∀ x ∈ S ∩ initialBand M (-(100*i) - 1),
        (i = 0 ∨ bandCutoff (δ i*M) ≤ relativeCurvatureRadius S x) →
        let s := cappedRadius S (‖x‖/100) x
        ∃ (e : E3) (j : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
          ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧
          tubeWallUnit S x e (s/2048) j u ∧ u 0 = 0 ∧
          let g := fun y => x + (s/2048) • (j y + u y • e)
          let D := ball (0:Plane) (min 1 (η/2))
          let d := relativeCurvatureRadius S x
          (∀ y ∈ D, g y ∈ countDomain S M δ i ∧ d * ‖Z (g y)‖ ≤ 4*B) ∧
          ∀ p ∈ D, ∀ q ∈ D, d * ‖Z (g p) - Z (g q)‖ ≤ 4*H * dist p q ^ γ := by
  intro i hi
  obtain ⟨η,H,hη,hH,hm⟩ := band_path_iteration hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hc hsup hn hone hγ ε ha ha' hJ hB hc' hd hstep L i hi
  refine ⟨η,H,hη,hH,?_⟩
  filter_upwards [hm,hball] with M hm' hb
  intro W Φ hmass hz hZ Z
  have hα : |bandExponent α c i| ≤ 1 := by
    have hpos : 0 < bandExponent α c i := mul_pos ha (pow_pos (sub_pos.mpr hc'.2) _)
    rw [abs_of_pos hpos]
    exact (mul_le_of_le_one_right ha.le
      (pow_le_one₀ (sub_pos.mpr hc'.2).le (sub_le_self 1 hc'.1))).trans ha'
  have hold := hm' hmass hz (fun l hl => hZ l hl.le) _ hα
  refine ⟨hold,?_⟩
  intro x hx hcut
  have hx' : x ∈ initialBand M 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := hx.2
    exact ⟨h₁,by linarith only [h₂,Nat.cast_nonneg (α := ℝ) i],
      by linarith only [h₃,Nat.cast_nonneg (α := ℝ) i]⟩
  exact band_graph_modulus hs hp hx hcut ((hb x hx').trans inter_subset_left) hH
    (hZ i le_rfl) hold


end RemovableSingularityLean.Weights
