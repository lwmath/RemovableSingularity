/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandProjectedRec
public import RemovableSingularityLean.Weights.BandFirstC1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Projected recurrence for the first normalized density

§6. Use the same subsequence, initial
gradient estimate and positive normalizer. The choice of charts
and the threshold for the remainder are uniform in the decrement.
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

open RemovalCriteria

theorem band_first_rec {α : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hstart : bandStart S α) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ ρ : ℝ, 0 < ρ → ∀ᶠ q in atTop,
      let M := initialScale (j q)
      let W := initialWeight S α ε M
      ∀ x ∈ countDomain S M δ 1, ∃ p n s a, bandFrame S M δ 0 x p n s a ∧
      ∀ c : ℝ, 0 ≤ c →
      let L := δ 1*M
      let g := scaledKernel k L J
      let T := bandLength L
      let b := fun y => a y x
      let m := fun y => bandMass W (p x) (n x) (b y)
      let F := bandIterate S α ε M δ k J c 1
      let Z := fun y => svProj (gapBaseNormal S x x) (bandZ S W α (bandHit p n a y x))
      let I := ∫ u, bandH g α s b m T Z u ∂biasMeasure
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let D := ∫ u, bandA g α s 0 b m T Y u ∂biasMeasure
      let K := ∫ u, bandTerminal g α s b m T u ∂biasMeasure
      ∃ R : E3, relativeCurvatureRadius S x * ‖R‖ ≤ ρ ∧
        bandZ S F ((1-c)*α) x =
          bandZ S W α x - c • I + (c*α) • D + (c*α*K) • bandR S x + c • R := by
  obtain ⟨_,_,_,_,_,_,_,j,hj,ht,hinit,hweight⟩ := band_first_weight hs hp h hstart ha ha'
  refine ⟨j,hj,ht,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep ρ hρ
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hweight hk hk' hnn hone he hJ hε hd hstep,
    hm.eventually (band_frame hs hp h hd hstep 1),
    hm.eventually (band_projected_rec hs h hd 1 hε.1.le hρ hk hk' hnn hone hJ)]
    with q hq hq' hf hr
  intro M W x hx
  obtain ⟨p,n,s,a,hf'⟩ := hf 0 (by decide) x hx
  refine ⟨p,n,s,a,hf',?_⟩
  intro c hc L g T b m F Z I Y D K
  have hb (z) (hz : z ∈ countDomain S M δ 0) :
      relativeCurvatureRadius S z * ‖bandZ S W α z‖ ≤ ε := by
    have hr' : 0 < ‖z‖ := hz.1.2.1
    have hd' : relativeCurvatureRadius S z ≤ 1 := (div_le_iff₀ hr').mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖z‖ / 100) S z).trans (by linarith only [hr']))
    exact (mul_le_of_le_one_left (norm_nonneg _) hd').trans (hq.2.2.2.2.2.1 z hz.1.1).2
  have hrec := hr 0 (by decide) x hx p n s a hf' W α ha ha' hb
    (band_initial_pos hq.1 δ) (band_initial_regular E3 S α ε M δ) _ c (hq'.2.2.2 c hc).1
  have hF : F = countWeight (countCore S M δ 1) W (countPhi S W k α L J) c := by
    simp only [F,bandIterate,bandExponent,pow_zero,mul_one,W,L]
  rw [hF]
  exact hrec

end RemovableSingularityLean.Weights
