/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandUniformPhi
public import RemovableSingularityLean.Weights.BandRetainedCore
public import RemovableSingularityLean.Weights.BandCoreNext
import Mathlib.Tactic.Linarith

/-!
# Quantitative normalization of one update

§6. Fix the segment constant before the counting
parameters. Only the preceding moment and gradient bound enter.
Separate the loss near the ends and the old cutoff from the
quadratic loss at the new cutoff.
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

theorem band_quantitative (hB : 0 ≤ B) (hK : 0 ≤ K) :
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
      IntegrableOn W (countCore S M δ i) radialMeasure →
      (∫ x in countCore S M δ i, W x ∂radialMeasure) = 1 →
      ∀ E₀ : ℝ, (∫ x in countCore S M δ i \ (countInterior S M δ i ∩ countBand M (i+1)),
        W x ∂radialMeasure) ≤ E₀ →
      let L := δ (i+1)*M
      let Φ := countPhi S W k θ L J
      let R := countCore S M δ (i+1)
      let Z := countNormalizer R W Φ c
      let V := countWeight R W Φ c
      let e := E₀ + bandCutoff L ^ 2 * K
      e < 1 → 1 - e ≤ (∫ x in R, W x ∂radialMeasure) ∧
        0 < Z ∧ Z ≤ C ^ c / (1-e) ∧
        ∀ x ∈ countDomain S M δ (i+1), 0 < V x ∧ V x ≤ C ^ c / (1-e) * exp (c*L) * W x := by
  obtain ⟨C,hC,hφ⟩ := band_uniform_phi hB hK
  refine ⟨C,hC,?_⟩
  intro S hs hp h δ hd hstep N k hk hsupp hn hone he J α c hJ ha ha' hc hu φ hf hmon hl hr η hη
  filter_upwards [hφ hs hp h hd hstep N hk hsupp hn hone he hJ ha ha' hc hu hf hmon hl hr hη,
    band_shortening hs hp h hd hstep N,band_regular E3 hs hp h hd hstep N hk hsupp hn hone hJ,
    eventually_ge_atTop (0 : ℝ)] with M hbound hshort hregular hM
  intro i hi θ W hw hreg hZ hint hmoment hiW hunit E₀ hloss L Φ R Z V e he'
  obtain ⟨hsub,hv,hcut⟩ := hshort i hi
  obtain ⟨hg,hg',_⟩ := band_inverse_square hs hp hf hmon hl hr hη
    (mul_nonneg (hd (i+1)).le hM) hw hreg hint hmoment
  have hret : 1 - e ≤ ∫ x in R, W x ∂radialMeasure := by
    unfold e
    rw [← sub_sub]
    exact band_retained_core hs hp hsub hv hcut hw hiW hunit hloss hg hg'
  have hθ : 0 < θ := mul_pos ha (pow_pos (sub_pos.mpr hu) _)
  have hc' := band_core_continuous hs (hregular i hi W hw hreg θ hθ R c).1
  have hm := count_core_measurable hs hp M δ (i+1)
  have hA := hsub.trans hv
  have hprior := hA.trans (count_core_subset S M δ i)
  obtain ⟨hz,hz',_,_,hh⟩ := band_normalize hm (count_core_subset S M δ (i+1)) hc
    (zero_lt_one.trans_le hC) he' (fun x hx => hw x (hprior hx))
    (hiW.mono_set ((count_core_subset S M δ (i+1)).trans hA)) hret
    (hc'.aestronglyMeasurable hm) (L := L)
    (fun x hx => (hbound i hi W hw hreg hZ hint hmoment x hx _ (Or.inl rfl)).2)
  exact ⟨hret,hz,hz',hh⟩

end RemovableSingularityLean.Weights
