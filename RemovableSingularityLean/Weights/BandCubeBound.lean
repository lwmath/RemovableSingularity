/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeFiber
public import RemovableSingularityLean.Weights.BandCubeIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Both operator integrals over a retained cube

§6. Use the same graph parametrization in the
density and output comparisons. The exceptional set is pulled
back by the inverse of the height map only on its finite image.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OrderedLine MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3

theorem band_cube_bound {k : ℝ → ℝ} {ζ θmin B K : ℝ}
    (hζ : 0 < ζ) (hmin : 0 < θmin) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hk : ContDiff ℝ 1 k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) :
    ∃ J₀ : ℝ, ∃ hj₀ : 1 ≤ J₀, ∀ J : ℝ, ∀ hj : J₀ ≤ J, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 6 ∧
    ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∀ {S A : Set E3} {o e : E3} {a L p t θ L₀ T ε τ ξ H G b N : ℝ}
      {u : Fin 3 → ℝ} {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ}
      {W Φ X O E m q : E3 → ℝ} {Z ν : E3 → E3}
      {B' : E3 →L[ℝ] E3} {R : E3 → E3 →L[ℝ] E3},
    embedded_surface S → 0 < a → 0 < ‖o‖ →
    ∀ hv : bandCommonList S o e a L j v,
    (∀ z ∈ S, bandCube p t u z = bandCube p t u o →
      ∃ i ∈ bandAtoms S o e L, |i| ≤ L/8 ∧
        ∃ y ∈ ball (0:Plane) (1/4), o + a • (j y + v i y • e) = z) →
    ∀ hlo : θmin ≤ θ, θ ≤ 1 → ∀ ht : 0 < T, T ≤ 1 →
    let g := scaledKernel k L₀ J
    let D := relativeCurvatureRadius S
    let C := 4*K*B^2
    let r := fun x => 1/(D x)^2
    let err := fun x => ((C+2)*ε + A.indicator (fun _ => G*C) x)*r x
    let U₀ := S ∩ {z | bandCube p t u z = bandCube p t u o}
    let I₀ := fun f : E3 → ℝ => ∫ x in U₀, (m x*q x)*f x ∂μ
    0 ≤ b → 0 ≤ N → 0 ≤ q o → ε ∈ Icc (0:ℝ) 1 → 0 ≤ ξ → τ ≤ ξ →
    exp (5*ξ)-1 ≤ ε → G = exp (c*L₀)*exp (c*H+3*ξ) → 1 ≤ G →
    (∀ x ∈ U₀, -H ≤ Φ x ∧ 0 ≤ X x ∧ O x ∈ Icc 0 (C*r x) ∧ E x ∈ Icc 0 (C*r x)) →
    (∀ x ∈ U₀, x ∉ A → ∀ y, ‖x-y‖ ≤ 2*T*‖x‖ → bandCube p t u y = bandCube p t u o) →
    (∀ x ∈ U₀, ∀ i ∈ bandAtoms S o e L, ∀ y ∈ ball (0:Plane) 1,
      let Y := fun z => o + a • (j z + v i z • e)
      let d := joArea Y y * m x
      Y y = x → ‖fderiv ℝ (v i) y‖^2 ≤ τ → (‖ν x-e‖ < τ ∨ ‖-ν x-e‖ < τ) →
      0 ≤ d ∧ 0 ≤ q x ∧ q o ≤ q x * exp ξ ∧ q x ≤ q o * exp ξ ∧
      ∀ z : ℝ,
        let D' := a^2 * (b * (W x * exp (c*z) * N))
        (|z-Φ x| ≤ ξ → d ≤ D' * exp (4*ξ) ∧ D' ≤ d * exp (3*ξ)) ∧
        ∀ H' : ℝ, -H' ≤ Φ x → z ≤ L₀ → D' ≤ d * exp (c*L₀) * exp (c*H' + 2*ξ)) →
      (∀ y ∈ ball (0:Plane) (1/4),
      let U := fun i => o + a • (j y + v i y • e)
      let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (U i) = bandCube p t u o)
      let z := fun i => a*v i y/‖o‖
      let w := (W ∘ U) ∘ Function.invFunOn z (I : Set ℝ)
      let V := (fun i => B' (Z (U i))) ∘ Function.invFunOn z (I : Set ℝ)
      ∃ hw : ∀ b ∈ I.image z, 0 < w b,
      ∀ r ∈ I,
        let x := U r
        x ∈ S ∧ 0 < ‖x‖ ∧ ‖fderiv ℝ (v r) y‖^2 ≤ τ ∧
        (‖ν x-e‖ < τ ∨ ‖-ν x-e‖ < τ) ∧
        0 < D x ∧ (∀ i ∈ I, D x ≤ 2*D (U i)) ∧ ‖R x‖ ≤ K ∧ D x*‖V (z r)‖ ≤ B ∧
        ((∀ b, ‖x-b‖ ≤ 2*T*‖x‖ → bandCube p t u b = bandCube p t u o) →
        ∃ Y : ℝ → E3,
          (∀ i ∈ I.image z, i ≠ z r → D x*‖Y i‖ ≤ B) ∧
          (∀ i ∈ I.image z, ∀ j ∈ I.image z, (z r < i ∧ z r < j) ∨ (i < z r ∧ j < z r) →
            D x*‖Y i - Y j‖ ≤ B * |log (|i-z r| / |j-z r|)|) ∧
          |atomPhi hw (hmin.trans_le hlo) (WithTop.coe_pos.mpr (show 0 < T from ht))
            (continuous_scaledKernel hk.continuous L₀ J)
            (scaledKernel_support hsup (zero_lt_one.trans_le (hj₀.trans hj)) L₀) (z r) - Φ x| ≤ τ ∧
          ‖V (z r)‖^2 - X x ≤ ε*(1/(D x)^2) ∧
          O x - ‖V (z r) - c • interiorAverage (I.image z) w g θ T V (z r)‖^2 ≤ ε*(1/(D x)^2) ∧
          E x - |edgeAverage (I.image z) w g θ T (fun _ _ i => R x (Y i)) V (z r)| ≤
            ε*(1/(D x)^2))) →
    IntegrableOn (fun x => (m x*q x)*X x) U₀ μ →
    IntegrableOn (fun x => (m x*q x)*O x) U₀ μ →
    IntegrableOn (fun x => (m x*q x)*E x) U₀ μ →
    IntegrableOn (fun x => (m x*q x)*r x) U₀ μ →
    IntegrableOn (fun x => (m x*q x)*err x) U₀ μ →
    I₀ O ≤ (1+ζ*c)^2 * (I₀ X + I₀ err) + I₀ err ∧
    I₀ E ≤ K*B*B*ζ * (4*I₀ r + I₀ err) + I₀ err := by
  classical
  have hb' := zero_lt_one.trans_le hB
  have hk' := zero_lt_one.trans_le hK
  obtain ⟨J₀,hj₀,h⟩ := band_cube_operator hζ hmin hb' hb' hk' hk hsup hp hone
  refine ⟨J₀,hj₀,?_⟩
  intro J hj
  obtain ⟨c₀,hc₀,hc',hop⟩ := h J hj
  refine ⟨c₀,hc₀,hc',?_⟩
  intro c hc hcc S A o e a L p t θ L₀ T ε τ ξ H G b N u j v W Φ X O E m q Z ν B' R
    hs ha ho hv hcover hlo hθ ht ht' g D C r err U₀ I₀ hb hN hq hε hξ hτ hex hG hG'
    hpt hface hdens hcmp hX hO hE hr herr
  have hC : 4 ≤ C := by
    have hu : 1 ≤ B^2 := one_le_pow₀ hB
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4) hK).trans
      (le_mul_of_one_le_right (by positivity) hu)
  refine band_cube_integral hs ha ho hv hcover (fun x => m x*q x) X O E r err
    ((1+ζ*c)^2) (K*B*B*ζ) hX hO hE hr herr ?_
  intro y hy
  let Y := fun i z => o + a • (j z + v i z • e)
  let U := fun i => Y i y
  let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (U i) = bandCube p t u o)
  let z := fun i => a*v i y/‖o‖
  let F := Function.invFunOn z (I : Set ℝ)
  let P := U ∘ F
  let w := W ∘ P
  let V := (fun i => B' (Z (U i))) ∘ F
  let d := fun l => joArea (Y (F l)) y * m (P l)
  have hmem (i) (hi : i ∈ I) : i ∈ bandAtoms S o e L :=
    hv.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp hi).1
  have hy' : y ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hy
  have hmono : StrictMonoOn (fun i => v i y) (bandAtoms S o e L) :=
    hv.2.2.2.2.2.2.2 _ hy'
  have hz : StrictMonoOn z I := fun i hi k' hk₁ hik =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hmono (hmem i hi) (hmem k' hk₁) hik) ha) ho
  have he (i) (hi : i ∈ I) : F (z i) = i := hz.injOn.leftInvOn_invFunOn hi
  have he' (i) (hi : i ∈ I) : P (z i) = U i := congrArg U (he i hi)
  obtain ⟨hw,hdata⟩ := hcmp y hy
  have hu (i) (hi : i ∈ I) : U i ∈ U₀ :=
    ⟨(hdata i hi).1,(Finset.mem_filter.mp hi).2⟩
  have hline := hop c hc hcc (s := I.image z) (m := w) (L := L₀) hw hlo hθ ht ht'
    (D ∘ P) (R ∘ P) V d (q ∘ P) (Φ ∘ P) (X ∘ P) (O ∘ P) (E ∘ P) (P ⁻¹' A)
    (a := a) hb hN hq hC hε hξ hex hG hG'
  have h₁ (l) (hl : l ∈ I.image z) :
      0 < D (P l) ∧ (∀ b ∈ I.image z, D (P l) ≤ 2*D (P b)) ∧ ‖R (P l)‖ ≤ K ∧
      D (P l)*‖V l‖ ≤ B ∧ 0 ≤ X (P l) ∧ ‖V l‖^2 ≤ C*r (P l) ∧
      O (P l) ∈ Icc 0 (C*r (P l)) ∧ E (P l) ∈ Icc 0 (C*r (P l)) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨_,_,_,_,hD,hpair,hR,hZ,_⟩ := hdata i hi
    obtain ⟨_,h₁,h₂,h₃⟩ := hpt _ (hu i hi)
    rw [he' _ hi]
    refine ⟨hD,?_,hR,hZ,h₁,?_,h₂,h₃⟩
    · intro l hl
      obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hl
      rw [he' _ hj']
      exact hpair _ hj'
    have hB' : B^2 ≤ C := le_mul_of_one_le_left (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le (by norm_num) hK)
    have hpow := (pow_le_pow_left₀ (mul_nonneg hD.le (norm_nonneg _)) hZ 2).trans hB'
    rw [mul_pow] at hpow
    unfold r
    rw [← div_eq_mul_one_div,le_div_iff₀' (pow_pos hD 2)]
    exact hpow
  specialize hline h₁
  have h₂ := hline (by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨_,_,hslope,hdir,_⟩ := hdata i hi
    have hweight := hdens _ (hu i hi) i (hmem i hi) y hy' rfl hslope hdir
    dsimp only [d,w,Function.comp_apply]
    rw [he' _ hi,he _ hi]
    exact ⟨hweight.1,hweight.2.1,hweight.2.2.1,hweight.2.2.2.1,(hpt _ (hu i hi)).1,
      hweight.2.2.2.2⟩) (by
    intro l hl hnot
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    change P (z i) ∉ A at hnot
    rw [he' _ hi] at hnot
    obtain ⟨_,_,_,_,_,_,_,_,hgood⟩ := hdata i hi
    obtain ⟨Y',hY,hlog,hΦ,hX',hO',hE'⟩ := hgood (hface _ (hu i hi) hnot)
    simp only [Function.comp_apply,he' _ hi]
    exact ⟨Y',hY,hlog,hΦ.trans hτ,hX',hO',hE'⟩)
  have heA (l) : (P ⁻¹' A).indicator (fun _ => G*C) l =
      A.indicator (fun _ => G*C) (P l) := by
    by_cases h : P l ∈ A
    · exact (indicator_of_mem (show l ∈ P ⁻¹' A from h) _).trans (indicator_of_mem h (fun _ => G*C)).symm
    exact (indicator_of_notMem (show l ∉ P ⁻¹' A from h) _).trans (indicator_of_notMem h _).symm
  simp only [d,Function.comp_apply,heA,mul_assoc] at h₂
  simp only [err,r,mul_assoc]
  exact h₂

end RemovableSingularityLean.Weights
