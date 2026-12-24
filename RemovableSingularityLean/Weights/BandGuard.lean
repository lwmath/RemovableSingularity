/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandQuantitative
public import RemovableSingularityLean.Weights.BandBaseError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform margin for the normalization integral

§6. At most two errors of size τ are charged before
the current cutoff. The cutoff itself costs at most τ, uniformly
over the finitely many levels. The comparison constant still
precedes the choice of τ.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {W V : E3 → ℝ} {k φ : ℝ → ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {M η ε B C K D H τ J c α : ℝ}

theorem band_guard (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → bandNeighbors S →
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
    (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
    ∀ {J α c : ℝ}, 0 < J → 0 < α → α ≤ 1 → 0 ≤ c → c < 1 →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → ∀ {η : ℝ}, 0 < η →
    ∀ {τ : ℝ}, 0 < τ → 3 * τ ≤ 1 / 2 →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      let θ := bandExponent α c i
      ∀ W : E3 → ℝ, (∀ x ∈ countDomain S M δ i, 0 < W x) →
      bandRegular E3 S (countDomain S M δ i) W →
      (∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B) →
      IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure →
      (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K →
      IntegrableOn W (countCore S M δ i) radialMeasure →
      (∫ x in countCore S M δ i, W x ∂radialMeasure) = 1 →
      (∫ x in countCore S M δ i \ (countInterior S M δ i ∩ countBand M (i+1)),
        W x ∂radialMeasure) ≤ τ + τ →
      let L := δ (i+1)*M
      let Φ := countPhi S W k θ L J
      let R := countCore S M δ (i+1)
      let Z := countNormalizer R W Φ c
      let V := countWeight R W Φ c
      1 - 3*τ ≤ (∫ x in R, W x ∂radialMeasure) ∧
        0 < Z ∧ Z ≤ C ^ c / (1 - 3*τ) ∧ C ^ c / (1 - 3*τ) ≤ 2 * C ^ c ∧
        ∀ x ∈ countDomain S M δ (i+1), 0 < V x ∧ V x ≤ C ^ c / (1 - 3*τ) * exp (c*L) * W x := by
  obtain ⟨C,hC,hq⟩ := band_quantitative hB hK
  refine ⟨C,hC,?_⟩
  intro S hs hp h δ hd hstep N k hk hsupp hn hone heq J α c hJ ha ha' hc hu φ hf hmon hl hr η hη
    τ hτ hτ'
  have he : ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, bandCutoff (δ (i+1)*M)^2 * K ≤ τ := by
    refine (Finset.eventually_all _).mpr ?_
    intro i hi
    filter_upwards [((band_base_error zero_lt_one (hd (i+1)) K).1.eventually
      (gt_mem_nhds hτ))] with M hm
    exact (le_add_of_nonneg_left (mul_nonneg hK (exp_pos _).le)).trans (le_of_lt hm)
  filter_upwards [hq hs hp h hd hstep N hk hsupp hn hone heq hJ ha ha' hc hu hf hmon hl hr hη,
    he,band_core_next hs hp h hd hstep N] with M hbound hcut hnext
  intro i hi θ W hw hreg hZ hint hmoment hiW hunit hloss L Φ R Z V
  have he' : τ + τ + bandCutoff L ^ 2 * K ≤ 3*τ := by
    have hh : bandCutoff L ^ 2 * K ≤ τ := hcut i hi
    linarith only [hh]
  obtain ⟨hr',hz,hz',hv⟩ := hbound i hi W hw hreg hZ hint hmoment hiW hunit
    (τ+τ) hloss (he'.trans_lt (by linarith only [hτ']))
  have hp' : 0 < 1 - 3*τ := by linarith only [hτ']
  have hnn := Real.rpow_nonneg (zero_le_one.trans hC) c
  have hle := div_le_div_of_nonneg_left hnn hp' (sub_le_sub_left he' 1)
  refine ⟨(sub_le_sub_left he' 1).trans hr',hz,hz'.trans hle,?_,?_⟩
  · rw [div_le_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_left hτ' hnn]
  intro x hx
  have hsub := count_core_subset S M δ i (hnext i hi hx)
  exact ⟨(hv x hx).1,(hv x hx).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (exp_pos _).le)
      (hw x hsub).le)⟩

end RemovableSingularityLean.Weights
