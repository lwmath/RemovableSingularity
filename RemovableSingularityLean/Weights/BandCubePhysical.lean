/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeLabels
public import RemovableSingularityLean.Weights.BandLinePhysical
public import RemovableSingularityLean.Weights.BandLineAtom
public import RemovableSingularityLean.Weights.BandNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing the actual operators at an interior atom

§6. The vertical mass and second field on the whole fiber
are independent of the chosen atom. Only the first field depends on it.
The normal count and normal field use the orientation in the physical
frame. The two linear maps allow the fixed metric and its dual.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OrderedLine MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_cube_physical {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {c e : E3} {a L p t : ℝ} {u : Fin 3 → ℝ}
      {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ} {y w : Plane} {r b σ q : ℝ}
      {τ : ℝ → ℝ} {M θ A γ η H ℓ ε α β J A₀ C₀ : ℝ} {δ : ℕ → ℝ} {l : ℕ} {W : E3 → ℝ}
      {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ},
    embedded_surface S → proper_in S P₀ →
    (∀ x ∈ countDomain S M δ l, 0 < W x) →
    bandRegular E3 S (countDomain S M δ l) W →
    (∀ x ∈ countDomain S M δ l, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ A) →
    bandPathModulus S (countDomain S M δ l) (bandZ S W θ) γ η H →
    0 < a → ∀ (hv : bandCommonList S c e a L j v),
    (∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ i ∈ bandAtoms S c e L, |i| ≤ L/8 ∧
        ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v i y • e) = z) →
    0 < ‖c‖ → 0 < p → 2*exp 1*p ≤ 1/2 → y ∈ ball 0 (1/4) →
    r ∈ bandAtoms S c e L → τ r = 0 → StrictMonoOn τ (bandAtoms S c e L) →
    q ≤ 1/2 → 2*q + 4*exp 1*p ≤ 1/4 → 2*q + 4*exp 1*p ≤ ε →
    (∀ i ∈ bandAtoms S c e L, ∀ k ∈ bandAtoms S c e L, i < k →
      |(τ k-τ i)-(v k y-v i y)| ≤ q*(v k y-v i y)) →
    0 < ℓ → ℓ ≤ η → 2*ℓ ≤ 1/16384 → 8*(A+1)*ℓ ≤ ε → H*ℓ^γ ≤ ε →
    ε ∈ Ioc (0:ℝ) (1/2) → 0 ≤ A → 0 ≤ A₀ → 0 ≤ C₀ → 0 < α → 0 < β →
    ∀ (B R : E3 →L[ℝ] E3) (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J),
    let X := fun i => c + a • (j y + v i y • e)
    let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (X i) = bandCube p t u c)
    let x := X r
    let N := j w + b • e
    let L₀ := δ (l+1)*M
    let T := bandLength L₀
    let D := relativeCurvatureRadius S x
    let z := fun i => a*v i y/‖c‖
    let m := (W ∘ X) ∘ Function.invFunOn z (I : Set ℝ)
    let Z := bandZ S W θ
    let V := (fun i => B (Z (X i))) ∘ Function.invFunOn z (I : Set ℝ)
    let Y := fun v => bandRaise x (bandHeightForm P h x v)
    let g := scaledKernel k L₀ J
    0 < ‖x‖ → ‖N‖ = 1 → σ^2 = 1 → N = σ • n x →
    bandFrame S M δ l x P n s h →
    (∀ v, ‖x-v‖ ≤ 2*T*‖x‖ → bandCube p t u v = bandCube p t u c) →
    (∀ i ∈ bandAtoms S c e L, x + (a*τ i) • N ∈ S ∧
      y + τ i • w ∈ ball 0 1 ∧ v r y + τ i*b = v i (y + τ i • w) ∧
      ∀ k : ℝ, y + k • w ∈ ball 0 1 → v r y + k*b = v i (y + k • w) → k = τ i) →
    (∀ i ∈ I, X i ∈ countInterior S M δ l ∧
      β*‖B‖*max 1 A ≤ relativeCurvatureRadius S (X i) ∧
      3*a*(|τ i| * ‖w‖) ≤ ℓ*cappedRadius S (‖X i‖ / 100) (X i)) →
    α*‖R‖*A₀ ≤ D → (∀ i ∈ s, i ≠ 0 → D * ‖Y i‖ ≤ A₀) →
    (∀ i ∈ s, ∀ j ∈ s, 0 < i*j → |i| < |j| →
      D * ‖Y j - Y i‖ ≤ C₀ * min 1 |log (|i|/|j|)|) →
    ∃ (hi : r ∈ I) (hm : ∀ z' ∈ I.image z, 0 < m z') (U : ℝ → E3),
      let F := logAverage hm (Finset.mem_image_of_mem z hi) hθ
        (WithTop.coe_pos.mpr (show 0 < T from exp_pos _)) (continuous_scaledKernel hk.continuous L₀ J)
        (scaledKernel_support hsup (zero_lt_one.trans_le hJ) L₀)
      let w₀ := bandMass W x (n x)
      let Z₀ := fun t => B (Z (bandPoint x (n x) t))
      (∀ i ∈ I.image z, D*‖U i‖ ≤ A₀) ∧
      (∀ i ∈ I.image z, ∀ j ∈ I.image z, (z r < i ∧ z r < j) ∨ (i < z r ∧ j < z r) →
        D*‖U i - U j‖ ≤ 3*C₀ * |log (|i-z r| / |j-z r|)|) ∧
      |F - countPhi S W k θ L₀ J x| ≤ C*ε ∧
      β*‖interiorAverage (I.image z) m g θ T V (z r) - interiorAverage s w₀ g θ T Z₀ 0‖ ≤ C*ε ∧
      (α*β)*|edgeAverage (I.image z) m g θ T (fun _ _ i => R (U i)) V (z r) -
        edgeAverage s w₀ g θ T (fun _ _ i => R (Y i)) Z₀ 0| ≤ C*ε := by
  obtain ⟨C,hC,Hcmp⟩ := band_line_physical hk hsup hk₀ hone
  refine ⟨C,hC,?_⟩
  intro S c e a L p t u j v y w r b σ q τ M θ A γ η H ℓ ε α β J A₀ C₀ δ l W P n s h
    hs hp hw hreg hZ hm ha hv hcover hc hp' hsmall hy hr ht hmono hq hq' hqε hgap
    hℓ hη hsm hmass hosc hε hA ha₀ hc₀ hα hβ B R hθ hθ' hJ
    X I x N L₀ T D z m Z V Y g hx hn hσ hN hf hint hh hI hR hY hlip
  let d := fun i => a*τ i/‖x‖
  have hs' : |σ| = 1 := by rw [← sqrt_sq_eq_abs,hσ,sqrt_one]
  obtain ⟨hi,hz,hd,h0,he,herr⟩ := band_cube_window ha hv hcover hc hp' hsmall hy hr ht
    hmono hq hgap hx hn hσ hN hf hint (fun i hi => ⟨(hh i hi).1,(hh i hi).2.2.2⟩)
  obtain ⟨hm',hdata⟩ := band_cube_labels hs hp hw hreg (by rw [abs_of_pos hθ]; exact hθ') hA hZ hm
    ha hv hy hℓ hη hsm hmass hosc B hβ (n x) hx hN hz hI
    (fun i hi => ⟨(hh i hi).2.1,(hh i hi).2.2.1⟩)
  have hc' : bandCube p t u x = bandCube p t u c := (Finset.mem_filter.mp hi).2
  have ho : StrictMonoOn (fun i => v i y) (bandAtoms S c e L) :=
    hv.2.2.2.2.2.2.2 _ (ball_subset_ball (by norm_num) hy)
  obtain ⟨U,hU,hUb,hUl⟩ := band_line_atom hf hc hx hp' hsmall hc' ha hr ho hmono ht hq'
    hgap ha₀ hc₀ hs' hN (fun i hi => (hh i hi).1) hY hlip
  have hmI (i) (hi : i ∈ I) : i ∈ bandAtoms S c e L :=
    hv.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp hi).1
  let U' := (U ∘ z) ∘ Function.invFunOn z (I : Set ℝ)
  have hU' (i) (h : i ∈ I.image z) : U' i = U i ∧ i ∈ z '' bandAtoms S c e L := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact ⟨congrArg (U ∘ z) (hz.injOn.leftInvOn_invFunOn hk),⟨k,hmI k hk,rfl⟩⟩
  refine ⟨hi,hm',U',?_,?_,?_⟩
  · intro i hi
    rw [(hU' i hi).1]
    exact hUb i
  · intro i hi j hj hij
    rw [(hU' i hi).1,(hU' j hj).1]
    exact hUl i (hU' i hi).2 j (hU' j hj).2 hij
  have hsf : (bandAtoms S x (n x) T).Finite := s.finite_toSet.subset fun i hi' =>
    (hf.2.2.2.2.2.2.2.2.1 i).mpr (by rw [hf.1]; exact hi')
  have hse : bandSupport S x (n x) T = s := by
    ext i
    rw [mem_band_support hsf,hf.2.2.2.2.2.2.2.2.1,hf.1]
  have hφ : countPhi S W k θ L₀ J x = bandPhi S W k θ L₀ J x (n x) := by
    have H := hf.2.2.2.2.2.2.1.self_of_nhds
    rw [hf.1] at H
    unfold countPhi
    rcases H with H|H
    · rw [H]
    rw [H,band_phi_neg hsf]
  have hD₀ : 0 < D := div_pos (cappedRadius_pos hs (by positivity) (hI r hi).1.1.1) hx
  have hRu (i : ℝ) : α*‖R (U (z i))‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hD₀
    have h₁ := mul_le_mul_of_nonneg_left (R.le_opNorm (U (z i))) hα.le
    have h₂ : D * ‖U (z i)‖ ≤ A₀ := hUb _
    linarith only [mul_le_mul_of_nonneg_left h₁ hD₀.le,
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ α*‖R‖),hR]
  rw [hφ,← hse]
  exact Hcmp (W := W) (b := d) hsf hσ hi hz hd h0 (by rw [hse];exact he) hm' hε
    (fun i hi => ⟨(hdata i hi).1,(hdata i hi).2.1⟩)
    (fun i hi hir => (herr i hi hir).trans (mul_le_mul_of_nonneg_right hqε (abs_nonneg _)))
    hα hβ (fun i => B (Z (X i))) (fun i => R (U (z i))) (fun i => R (Y i))
    (fun t => B (Z (bandPoint x (n x) t))) (fun i hi => (hdata i hi).2.2.1)
    (fun i _ _ => hRu i) (fun i hi ht' =>
      ⟨(hdata i hi).2.2.2,fun hir => congrArg R (hU i (hmI i hi) hir (.inl ht')).2⟩)
    hθ hθ' hJ

end RemovableSingularityLean.Weights
