/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterMatch
public import RemovableSingularityLean.Weights.BandDiskFamily
public import RemovableSingularityLean.Weights.BandCommonGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The later average at a displaced center

§6. Changing the orientation of the second normal
does not affect the logarithmic average.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a L : ℝ} {j : Plane →ₗᵢ[ℝ] E3}
  {u : ℝ → Plane → ℝ} {y : Plane}

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)



theorem band_later_chart {M θ B p J K C ϑ : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    {k : ℝ → ℝ} (hk : Continuous k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hj : 0 < J)
    (hθ : 0 < θ) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hlo : ϑ/2 ≤ θ) (hθ' : |θ| ≤ 1)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) (hB : 0 ≤ B)
    (hZ : ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B)
    (ha : 0 < a) (hc : 0 < ‖c‖) (h : bandCommonList S c e a L j u)
    (hC : 0 ≤ C) (hp₀ : 0 < p) (hp₁ : p ≤ 1/2) (hK : 0 < K)
    {r : ℝ} (hr : r ∈ bandAtoms S c e L)
    (hy : y ∈ ball 0 (1/4))
    (hgap : ‖D (u r) y - D (u 0) y‖ ≤ C * (|r-0| * ‖c‖/a)) :
    let x := c + a • (j y + u r y • e)
    let L' := δ (i+1)*M
    let T := bandLength L'
    let A := 1 + (54+2*C)
    0 ≤ L' → J + log K ≤ L'/2 → T ≤ L →
    6*A*p ≤ T/4 → 4*(A*p*‖c‖) ≤ a/16384 → ‖x-c‖ ≤ p*‖c‖ →
    (bandAtoms S c e T).Finite → 0 ∈ bandSupport S c e T →
    (∀ t ∈ bandSupport S c e T, bandPoint c e t ∈ countInterior S M δ i ∧
      a ≤ cappedRadius S (‖bandPoint c e t‖ / 100) (bandPoint c e t)) →
    (∀ t ∈ bandSupport S c e T, 0 < bandMass W c e t) →
    ∑ t ∈ bandSupport S c e T, bandMass W c e t ≤ K →
    (∀ n, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      (bandAtoms S x n T).Finite ∧ 0 ∈ bandSupport S x n T ∧
        ∀ t ∈ bandSupport S x n T, 0 < bandMass W x n t) →
    bandPhi S W k θ L' J x (gapBaseNormal S x x) - bandPhi S W k θ L' J c e ≤
      θ * (16*(B+1)*(A*p*‖c‖)/a/θ + 4*(6*A*p)*exp (3*L'/ϑ)) := by
  intro x L' T A hL hJ hT hshort hsmall hx hf hz hd hpos hmass hdom
  have hx' : ‖x-c‖ ≤ a*(p*‖c‖/a) := by rwa [mul_div_cancel₀ _ ha.ne']
  obtain ⟨hy',hr',w,b,hw',hb,hunit,hn⟩ := band_later_normal hs ha h hC hy hr hgap hx'
  let n := j w + b • e
  obtain ⟨hf',hz',hpos'⟩ := hdom n hn
  have he : bandPhi S W k θ L' J x n = bandPhi S W k θ L' J x (gapBaseNormal S x x) := by
    change n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x at hn
    rcases hn with hn|hn
    · rw [hn]
    rw [hn]
    exact band_phi_neg (hdom _ (Or.inl rfl)).1 W k θ J
  have ht : T ≤ 1 := by
    unfold T bandLength
    rw [exp_le_one_iff]
    linarith only [hL]
  have hm := band_later_match hs hp hw hreg hθ' hB hZ ha hc h ht hT hp₀ hp₁
    (by positivity : 0 ≤ 54+2*C) hshort hsmall hf hd hr hy hy' hr' hw' hb hunit hx hf'
  rw [← he]
  have hA : 0 < A := by unfold A; positivity
  exact band_later_phi hk hsup hnn hone hj hθ hϑ hϑ' hlo hL hK hJ
    (by positivity : 0 ≤ 6*A*p) (by positivity : 0 ≤ 16*(B+1)*(A*p*‖c‖)/a)
    hpos hpos' hz hz' hmass hm

end RemovableSingularityLean.Weights
