/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLineSquare
public import RemovableSingularityLean.Weights.BandLineDual
public import RemovableSingularityLean.OrderedLine.WeightInteriorMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Physical output errors for the two line estimates

§6. Choose one dual map for the entire cube,
before selecting any atom or either of the two mixed pairings.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature Real OrderedLine MeasureTheory
open scoped RealInnerProductSpace

private theorem band_output_interior {s : Finset ℝ} {m g : ℝ → ℝ} {θ T L J A d : ℝ}
    (hm : ∀ i ∈ s, 0 < m i) (h0 : 0 ∈ s) (hθ : 0 < θ) (ht : 0 < T)
    (hg : Continuous g) (hs : Function.support g ⊆ Set.Icc (L-J) (L+J))
    (hn : ∀ t, 0 ≤ g t) (hone : ∫ t, g t = 1) (hd : 0 < d) (hA : 0 < A)
    (Z : ℝ → E3) (hz : ∀ i ∈ s, d*‖Z i‖ ≤ A) (B : E3 →L[ℝ] E3) :
    d*‖interiorAverage s m g θ T Z 0‖ ≤ A ∧
    interiorAverage s m g θ T (B ∘ Z) 0 = B (interiorAverage s m g θ T Z 0) := by
  rw [interiorAverage_matrix hm h0 hθ hg hs,interiorAverage_matrix hm h0 hθ hg hs]
  refine ⟨?_,by simp only [map_sum,map_smul,Function.comp_apply]⟩
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd.le).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left hA.le
    (sum_interiorMatrix_le_one hm h0 hθ (WithTop.coe_pos.mpr ht) hg hs hn hone))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := interiorMatrix_nonneg hm h0 hi hθ hn (T : WithTop ℝ)
  rw [norm_smul,Real.norm_of_nonneg h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hz i hi) h

theorem band_cube_output {B : E3 →L[ℝ] E3} {l K : ℝ} (hl : 0 < l)
    (hb : ∀ v, l*‖v‖^2 ≤ ‖B v‖^2) (hK : ‖B‖ ≤ K) :
    ∃ R : (E3 →L[ℝ] E3) → E3 →L[ℝ] E3,
      (∀ Q, ‖R Q‖ ≤ (√l)⁻¹ * ‖Q‖) ∧
      ∀ {F : E3 → E3 → ℝ} {x n : E3} {s : Finset ℝ} {m g : ℝ → ℝ}
        {θ T L J A d c ε : ℝ},
      ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n) →
      (∀ w (t : ℝ), F x (t • w) = |t| * F x w) →
      (∀ i ∈ s, 0 < m i) → 0 ∈ s → 0 < θ → 0 < T →
      Continuous g → Function.support g ⊆ Set.Icc (L-J) (L+J) →
      (∀ t, 0 ≤ g t) → (∫ t, g t = 1) → 0 < d → 0 < A → 0 ≤ ε → c ∈ Set.Icc (0:ℝ) 1 →
      (∀ u w : E3, ⟪n,u⟫ = 0 →
        |⟪B u,B w⟫ - joP F (x,n) u w| ≤ (A*ε)*‖u‖*‖w‖) →
      ∀ (Z Y : ℝ → E3) (Q : E3 →L[ℝ] E3) (V : E3) (e : ℝ),
      (∀ i ∈ s, d*‖Z i‖ ≤ A) → ⟪n,Z 0⟫ = 0 →
      d/A * ‖V - interiorAverage s m g θ T (B ∘ Z) 0‖ ≤ ε →
      (d/A * (d/A))*|e - edgeAverage s m g θ T (fun _ _ i => R Q (Y i)) (B ∘ Z) 0| ≤ ε →
      let P := joP F (x,n)
      let H := svProj n (interiorAverage s m g θ T Z 0)
      let z := Z 0 - c • H
      let f := edgeAverage s m g θ T (fun _ _ i => Q (Y i)) Z 0
      ‖B (Z 0)‖^2 - P (Z 0) (Z 0) ≤ A^3*ε*(1/d^2) ∧
      P z z - ‖B (Z 0) - c • V‖^2 ≤ ((3*(2*A)^2+2*K*(2*A))*(A*ε))*(1/d^2) ∧
      |f| - |e| ≤ A^2*ε*(1/d^2) := by
  obtain ⟨R,hR,he⟩ := band_line_dual hl hb
  refine ⟨R,hR,?_⟩
  intro F x n s m g θ T L J A d c ε hn hF hh hm h0 hθ ht hg hs hg₀ hone hd hA hε hc
    hmetric Z Y Q V e hz htan hv hmix P H z f
  let W := interiorAverage s m g θ T Z 0
  obtain ⟨hw,heq⟩ := band_output_interior hm h0 hθ ht hg hs hg₀ hone hd hA Z hz B
  rw [heq] at hv
  have hc' : ‖c‖ ≤ 1 := by rw [Real.norm_of_nonneg hc.1];exact hc.2
  have hcW : d*‖c • W‖ ≤ A := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc') hd.le).trans hw
  have h₀ := hz _ h0
  refine ⟨?_,?_,?_⟩
  · have h := (abs_le.mp (hmetric _ (Z 0) htan)).2
    rw [real_inner_self_eq_norm_sq] at h
    refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 2)
      hε
    rw [mul_pow] at h'
    field_simp
    linarith only [h']
  · have hnorm : d*‖Z 0 - c • W‖ ≤ 2*A := by
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd.le).trans ?_
      linarith only [h₀,hcW]
    have hclose : d*‖B (Z 0 - c • W) - (B (Z 0) - c • V)‖ ≤ A*ε := by
      rw [map_sub,map_smul,show B (Z 0) - c • B W - (B (Z 0) - c • V) = c • V - c • B W by abel,← smul_sub,norm_smul]
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc') hd.le).trans ?_
      change d/A * ‖V - B W‖ ≤ ε at hv
      rwa [div_mul_eq_mul_div,div_le_iff₀ hA,mul_comm ε] at hv
    have hz' : svProj n (Z 0) = Z 0 := by
      change Z 0 - ⟪n,Z 0⟫ • n = _
      rw [htan,zero_smul,sub_zero]
    have h := band_line_square hn hF hh (mul_nonneg hA.le hε) hd hK hmetric hnorm hclose
    rw [map_sub,map_smul,hz'] at h
    exact h
  · have hh' : edgeAverage s m g θ T (fun _ _ i => R Q (Y i)) (B ∘ Z) 0 = f :=
      he s m g θ T (fun _ => Q) (fun _ => Y) Z 0
    rw [hh'] at hmix
    refine (abs_sub_abs_le_abs_sub f e).trans ?_
    rw [abs_sub_comm]
    field_simp at hmix ⊢
    linarith only [hmix]

end RemovableSingularityLean.Weights
