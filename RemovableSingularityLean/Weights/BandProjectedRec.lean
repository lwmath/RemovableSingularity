/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeanError
public import RemovableSingularityLean.Weights.BandProjection
public import RemovableSingularityLean.Weights.BandSurfaceRec
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Projected surface recurrence with a uniform remainder

§6. The error remains uniformly small after taking
both averages. Its coefficient in the equation is exactly c.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}

theorem band_projected_rec (hs : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hk : Continuous k) (hsupp : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      ∀ (U : Set E3) (c : ℝ), 0 < countNormalizer U W (countPhi S W k θ (δ (i+1)*M) J) c →
      let L := δ (i+1)*M
      let g := scaledKernel k L J
      let T := bandLength L
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let F := countWeight U W (countPhi S W k θ L J) c
      let Z := fun y => svProj (gapBaseNormal S x x) (bandZ S W θ (bandHit p n a y x))
      let I := ∫ u, bandH g θ s b m T Z u ∂biasMeasure
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let D := ∫ u, bandA g θ s 0 b m T Y u ∂biasMeasure
      let K := ∫ u, bandTerminal g θ s b m T u ∂biasMeasure
      ∃ R : E3, relativeCurvatureRadius S x * ‖R‖ ≤ ε ∧
        bandZ S F ((1-c)*θ) x =
          bandZ S W θ x - c • I + (c*θ) • D + (c*θ*K) • bandR S x + c • R := by
  filter_upwards [band_projection hs h hd N hB hε] with M hproj
  intro i hi x hx p n s a hf W θ hθ hθ' hb hw hreg U c hz L g T b m F Z I Y D K
  have he := hproj i hi x hx p n s a hf W θ (by rwa [abs_of_pos hθ]) hb
  have hrec := band_surface_rec hs hx hf hw hreg hθ hJ hk hsupp hn hone hz
  obtain ⟨hpx,_,_,_,_,_,_,hi₀,_,ha,hzero,hc,_⟩ := hf
  have hinj : Set.InjOn b s :=
    fun y hy z hz h' => (ha y hy).symm.trans (h'.trans (ha z hz))
  have hm : ∀ y ∈ s, 0 < m y := fun y hy => hw _ (hc y hy).2.2.2
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hsupp hJ L
  have hint : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hg')
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hd₀ : 0 < relativeCurvatureRadius S x :=
    div_pos (cappedRadius_pos hs (by positivity) hx.1.1) hr
  let V := fun y => bandRaise x (bandHitForm S W (bandHit p n a y) x) - θ • bandR S x
  let I' := ∫ u, bandH g θ s b m T V u ∂biasMeasure
  refine ⟨I - I',?_,?_⟩
  · rw [← le_div_iff₀' hd₀]
    exact band_mean_error hg hint (fun _ h => (hg' h).2)
      ((integral_scaledKernel hJ k L).trans hone) hθ (show 0 < T from exp_pos _)
      (scaledKernel_nonneg hn hJ L) hm hi₀ hinj hzero.self_of_nhds
      (V := Z) (W := V) (by positivity) (fun y hy => by
        rw [norm_sub_rev,le_div_iff₀' hd₀]
        exact he y hy)
  change bandZ S F ((1-c)*θ) x =
    bandZ S W θ x - c • I' + (c*θ) • D + (c*θ*K) • bandR S x at hrec
  rw [hrec]
  module

end RemovableSingularityLean.Weights
