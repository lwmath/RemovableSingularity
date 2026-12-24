/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLineOscillation
public import RemovableSingularityLean.Weights.BandCubeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The masses and the second field on the actual cube labels

§6. Take the full list in the area formula,
including the strip. Use the same change of coordinates at every atom.
The estimates apply before imposing the normal cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem band_cube_scale {B : E3 →L[ℝ] E3} {v : E3} {β d C ε : ℝ}
    (hβ : 0 < β) (hb : β*‖B‖ ≤ d)
    (hv : d*‖v‖ ≤ C) (hc : C ≤ ε) : β*‖B v‖ ≤ ε := by
  refine (mul_le_mul_of_nonneg_left (B.le_opNorm v) hβ.le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (hv.trans hc)

theorem band_cube_labels {S : Set E3} {c e : E3} {a L p t : ℝ} {u : Fin 3 → ℝ}
    {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ} {y w : Plane} {r b σ : ℝ}
    {τ : ℝ → ℝ} {M θ A γ η H ℓ ε β : ℝ} {δ : ℕ → ℝ} {l : ℕ} {W : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hw : ∀ x ∈ countDomain S M δ l, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ l) W) (hθ : |θ| ≤ 1) (hA : 0 ≤ A)
    (hZ : ∀ x ∈ countDomain S M δ l, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ A)
    (hm : bandPathModulus S (countDomain S M δ l) (bandZ S W θ) γ η H)
    (ha : 0 < a) (hv : bandCommonList S c e a L j v) (hy : y ∈ ball 0 (1/4))
    (hℓ : 0 < ℓ) (hη : ℓ ≤ η) (hsmall : 2*ℓ ≤ 1/16384)
    (hmass : 8*(A+1)*ℓ ≤ ε) (hosc : H*ℓ^γ ≤ ε)
    (B : E3 →L[ℝ] E3) (hβ : 0 < β) (n : E3) :
    let X := fun i => c + a • (j y + v i y • e)
    let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (X i) = bandCube p t u c)
    let x := X r
    let d := fun i => a*τ i/‖x‖
    let Z := bandZ S W θ
    let z := fun i => a*v i y/‖c‖
    let m := (W ∘ X) ∘ Function.invFunOn z (I : Set ℝ)
    0 < ‖x‖ → j w + b • e = σ • n → StrictMonoOn z I →
    (∀ i ∈ I, X i ∈ countInterior S M δ l ∧
      β*‖B‖*max 1 A ≤ relativeCurvatureRadius S (X i) ∧
      3*a*(|τ i| * ‖w‖) ≤ ℓ*cappedRadius S (‖X i‖ / 100) (X i)) →
    (∀ i ∈ bandAtoms S c e L, y + τ i • w ∈ ball 0 1 ∧
      v r y + τ i*b = v i (y + τ i • w)) →
    (∀ k ∈ I.image z, 0 < m k) ∧
    ∀ i ∈ I, 0 < bandMass W x n (σ*d i) ∧
      |log (bandMass W x n (σ*d i)) - log (m (z i))| ≤ ε ∧
      β*‖B (Z (X i))‖ ≤ 1 ∧
      β*‖B (Z (X i)) - B (Z (bandPoint x n (σ*d i)))‖ ≤ ε := by
  intro X I x d Z z m hx hn hz hI hhit
  have he (i) (hi : i ∈ I) : m (z i) = W (X i) :=
    congrArg (W ∘ X) (hz.injOn.leftInvOn_invFunOn hi)
  have hy' : y ∈ ball 0 1 := ball_subset_ball (by norm_num) hy
  have hdom (i) (hi : i ∈ I) : X i ∈ countDomain S M δ l := by
    have hu := (hI i hi).1
    have hpos := cappedRadius_pos hs (div_pos hu.1.2.1 (by norm_num : (0:ℝ) < 100)) hu.1.1
    exact (band_interior_ball hs hp hu hu.1.1 (by
      rw [intrinsicEDist_self hu.1.1]
      exact ENNReal.ofReal_pos.mpr (by positivity))).1
  constructor
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    rw [he i hi]
    exact hw _ (hdom i hi)
  intro i hi
  have hi' := hv.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp hi).1
  obtain ⟨hv',hsize,hlen⟩ := hI i hi
  obtain ⟨hz',heq⟩ := hhit i hi'
  obtain ⟨_,hpos,hlog,hfield⟩ := band_line_oscillation hs hp hw hreg hθ hA hZ hm ha hv
    hi' hy' hz' heq hℓ hη hsmall hx hv' hlen
  have hpt : bandPoint x n (σ*d i) = bandPoint x (j w + b • e) (d i) := by
    rw [hn,bandPoint,bandPoint,smul_smul,mul_assoc,mul_comm σ]
  rw [he i hi,bandMass,hpt]
  refine ⟨hpos,hlog.trans hmass,?_,?_⟩
  · have hd := hZ _ (hdom i hi)
    have hA' : 0 < relativeCurvatureRadius S (X i) :=
      div_pos (cappedRadius_pos hs (div_pos hv'.1.2.1 (by norm_num)) hv'.1.1) hv'.1.2.1
    have h := mul_le_mul_of_nonneg_left (B.le_opNorm (Z (X i))) hβ.le
    apply le_of_mul_le_mul_left _ hA'
    have h' := mul_le_mul_of_nonneg_left h hA'.le
    have h'' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ β*‖B‖)
    change relativeCurvatureRadius S (X i) * ‖Z (X i)‖ ≤ A at hd
    change β*‖B‖*(relativeCurvatureRadius S (X i) * ‖Z (X i)‖) ≤ _ at h''
    linarith only [h',h'', (mul_le_mul_of_nonneg_left (le_max_right 1 A)
      (by positivity : 0 ≤ β*‖B‖)).trans hsize]
  · rw [← map_sub]
    have hb := (mul_le_mul_of_nonneg_left (le_max_left 1 A)
      (by positivity : 0 ≤ β*‖B‖)).trans hsize
    rw [mul_one] at hb
    exact band_cube_scale hβ hb hfield hosc

end RemovableSingularityLean.Weights
