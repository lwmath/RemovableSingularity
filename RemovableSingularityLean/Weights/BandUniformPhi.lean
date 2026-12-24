/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandWeightComparison
public import RemovableSingularityLean.Weights.BandInverseSquare
public import RemovableSingularityLean.Weights.BandDiskSum
public import RemovableSingularityLean.Weights.BandRange
import Mathlib.Tactic.Positivity

/-!
# Uniform segment mass and potential from the preceding moment

§6. The comparison factor depends on the preceding
weighted gradient estimate. The mass estimate then uses only the
preceding interpolated moment on the interior.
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
variable {α ρ : ℝ}
variable {z : E3}
variable {η : ℝ} {φ : ℝ → ℝ}
variable {K : ℝ}

theorem band_uniform_phi (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → bandNeighbors S →
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
    (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
    ∀ {J α c : ℝ}, 0 < J → 0 < α → α ≤ 1 → 0 ≤ c → c < 1 →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → ∀ {η : ℝ}, 0 < η →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      let θ := bandExponent α c i
      ∀ W : E3 → ℝ, (∀ x ∈ countDomain S M δ i, 0 < W x) →
      bandRegular E3 S (countDomain S M δ i) W →
      (∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B) →
      IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure →
      (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K →
      ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let L := δ (i+1)*M
      let Φ := bandPhi S W k θ L J x n
      (∑ y ∈ bandSupport S x n (bandLength L), bandMass W x n y) ≤ C ∧
        -log C ≤ Φ ∧ Φ ≤ L := by
  obtain ⟨b,_,hcost⟩ := band_disk_sum
  let D := exp ((B+1)/4096)
  let C := max 1 (b * D * K)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro S hs hp h δ hd hstep N k hk hsupp hn hone he J α c hJ ha ha' hc hu φ hf hmon hl hr η hη
  filter_upwards [hcost hs hp h hd hstep N,band_phi_bounds hs hp h hd hstep N
    hk hsupp hn hone he hJ ha ha' hc hu,eventually_ge_atTop (0 : ℝ)] with M hm hphi hM
  intro i hi θ W hw hreg hZ hint hmoment x hx n hn' L Φ
  have ht : |θ| ≤ 1 := by
    have hpos : 0 < θ := mul_pos ha (pow_pos (sub_pos.mpr hu) _)
    rw [abs_of_pos hpos]
    exact (mul_le_of_le_one_right ha.le
      (pow_le_one₀ (sub_pos.mpr hu).le (sub_le_self 1 hc))).trans ha'
  have hg := band_inverse_square hs hp hf hmon hl hr hη (mul_nonneg (hd (i+1)).le hM)
    hw hreg hint hmoment
  have hsum := hm i hi W D K (exp_pos _) hK
    (fun z hz => (hw z (band_interior_subset hs hp hz)).le)
    (fun _ hz _ hw' => band_weight_comparison hs hp hw hreg ht hB hZ hz hw'.1.1)
    hg.2.2 x hx n hn'
  have hb : (∑ y ∈ bandSupport S x n (bandLength L), bandMass W x n y) ≤ C :=
    hsum.trans (le_max_right _ _)
  obtain ⟨hu',hl'⟩ := hphi i hi W hw x hx n hn'
  exact ⟨hb,hl' C hC hb,hu'⟩

end RemovableSingularityLean.Weights
