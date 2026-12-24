/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapEquation
import RemovableSingularityLean.OneSidedCurvature.NHJetBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quadratic error of the normal graph first variation

§2. On the height segment the area vector stays in the
half-annulus. Homogeneity and the polynomial jet estimate bound the
third derivatives of the actual graph density. Apply the mean value
inequality twice, first to its Hessian and then to its differential.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "V" => ℝ × E
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_jet_comp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : X → Y} {G : Y → ℝ} {w : X} {B C : ℝ}
    (hJ : ContDiff ℝ 3 J) (hG : ContDiffAt ℝ 3 G (J w))
    (hB : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k J w‖ ≤ B ^ k)
    (h₀ : ‖G (J w)‖ ≤ C) (h₁ : ‖D G (J w)‖ ≤ C) (h₂ : ‖D (D G) (J w)‖ ≤ C)
    (h₃ : ‖iteratedFDeriv ℝ 3 G (J w)‖ ≤ C) :
    ‖iteratedFDeriv ℝ 3 (G ∘ J) w‖ ≤ 6*C*B^3 := by
  let U := {y : Y | ContDiffAt ℝ 3 G y}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 3 G y from hy).eventually (by simp)
  have hc : ContDiffOn ℝ 3 G U := ho.contDiffOn_iff.mpr fun _ hy => hy
  have hw : w ∈ J ⁻¹' U := hG
  have hs := ho.preimage hJ.continuous
  have h := norm_iteratedFDerivWithin_comp_le (n := 3) (C := C) («D» := B)
    hc (hJ.contDiffOn (s := J ⁻¹' U)) (by decide)
    ho.uniqueDiffOn hs.uniqueDiffOn (mapsTo_preimage J U) hw (by
      intro k hk
      rw [iteratedFDerivWithin_of_isOpen k ho (show J w ∈ U from hG)]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl
      · rwa [norm_iteratedFDeriv_zero]
      · rwa [norm_iteratedFDeriv_one]
      · rwa [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      · exact h₃) (by
      intro k hk hk'
      rw [iteratedFDerivWithin_of_isOpen k hs hw]
      exact hB k hk hk')
  rw [iteratedFDerivWithin_of_isOpen 3 hs hw] at h
  norm_num [Nat.factorial] at h
  exact h

private theorem nh_flux_taylor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {w : X} {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ z ∈ segment ℝ 0 w, ContDiffAt ℝ 3 F z ∧ ‖iteratedFDeriv ℝ 3 F z‖ ≤ H) :
    ‖D F w - D F 0 - D (D F) 0 w‖ ≤ H * ‖w‖ ^ 2 := by
  have hc := convex_segment (0 : X) w (𝕜 := ℝ)
  have hx := left_mem_segment ℝ (0 : X) w
  have hd (z) (hz : z ∈ segment ℝ 0 w) : ContDiffAt ℝ 2 (D F) z :=
    (h z hz).1.fderiv_right le_rfl
  have hdiff (z) (hz : z ∈ segment ℝ 0 w) :
      ‖D (D F) z - D (D F) 0‖ ≤ H * ‖w - 0‖ := by
    refine (hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := D (D F))
      (fun a ha => ((hd a ha).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ?_ hx hz).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hH)
    intro a ha
    have hu := (h a ha).2
    rw [← norm_iteratedFDeriv_fderiv (n := 2),← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at hu
    exact hu
  have ht := hc.norm_image_sub_le_of_norm_fderiv_le' (f := D F)
    (fun z hz => (hd z hz).differentiableAt (by decide)) hdiff hx (right_mem_segment ℝ 0 w)
  rwa [sub_zero,mul_assoc,← sq] at ht

private theorem nh_ambient_value {G : W × W → ℝ} {x n : W} {L : ℝ}
    (hc : ContDiffAt ℝ 3 G (x,n))
    (hh : ∀ (z : W) (t : ℝ), 0 < t → G (x,t • z) = t * G (x,z))
    (hL : 0 < L) (hd : ‖D G (x,n)‖ ≤ 16*L) (hn : ‖n‖ ≤ 2) :
    ‖G (x,n)‖ ≤ 32*L := by
  have he : D G (x,n) (0,n) = G (x,n) := by
    have h := (hc.differentiableAt (by decide)).hasFDerivAt.comp n
      ((hasFDerivAt_const (𝕜 := ℝ) x n).prodMk (hasFDerivAt_id n))
    have hr := h.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at hr
    apply hr
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht using hh n t ht
  rw [← he]
  refine ((D G (x,n)).le_of_opNorm_le hd _).trans ?_
  rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left hn hL.le]

/-- First differential of the normal graph energy, including both
its height and its gradient component, expanded at the base sheet. -/
theorem nh_density_taylor {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Set W} {ε : ℝ} {G : W × W → ℝ},
      IsOpen U →
      (∀ y ∈ U, ∀ n : W, ∀ t : ℝ, 0 < t → G (y,t • n) = t * G (y,n)) →
      (∀ y ∈ U, ∀ n : W, n ≠ 0 → ContDiffAt ℝ 3 G (y,n)) →
      (∀ y ∈ U, ∀ n : W, ‖n‖ = 1 → ‖D G (y,n)‖ ≤ L ∧
        ‖D (D G) (y,n)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 G (y,n)‖ ≤ L) →
      ε ≤ 1/10 →
      ∀ (x n : W) (i : E →ₗᵢ[ℝ] W) (A : Shape) (w : V),
        closedBall x ε ⊆ U → ‖n‖ = 1 → ‖A‖ ≤ M →
        0 ≤ w.1 → w.1 * (1 + ‖A‖) + ‖w.2‖ ≤ ε →
        let F := G ∘ gapJet x n i (gapFrameCofactor A) A.trace A.det
        ‖D F w - D F 0 - D (D F) 0 w‖ ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨B,hB,hjet⟩ := nh_jet_bounds hM
  have hB' := zero_lt_one.trans_le hB
  refine ⟨6*(32*L)*B^3,by positivity,?_⟩
  intro U ε G ho hh hg hu he x n i A w hx hn hA hw hw' F
  let J := gapJet x n i (gapFrameCofactor A) A.trace A.det
  obtain ⟨hj,hbd⟩ := hjet x n i A hn hA
  refine nh_flux_taylor (by positivity) ?_
  intro p hp
  have hseg : 0 ≤ p.1 ∧ p.1 * (1 + ‖A‖) + ‖p.2‖ ≤ ε := by
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
    rw [smul_zero,zero_add]
    change 0 ≤ b * w.1 ∧ b * w.1 * (1 + ‖A‖) + ‖b • w.2‖ ≤ ε
    rw [norm_smul,Real.norm_of_nonneg hb,mul_assoc,← mul_add]
    exact ⟨mul_nonneg hb hw,(mul_le_of_le_one_left (by positivity)
      (by linarith only [ha,hab])).trans hw'⟩
  obtain ⟨hz,hsize⟩ := hseg
  have hpos := mul_nonneg hz (norm_nonneg A)
  have hza : p.1 * ‖A‖ ≤ ε := by linarith only [hsize,hz,norm_nonneg p.2]
  have hξ : ‖p.2‖ ≤ ε := by linarith only [hsize,hz,hpos]
  have hpe : p.1 ≤ ε := by linarith only [hsize,hpos,norm_nonneg p.2]
  have hp' : ‖p‖ ≤ 1 := by
    rw [Prod.norm_def,Real.norm_of_nonneg hz]
    exact (max_le hpe hξ).trans (he.trans (by norm_num))
  have hy : (J p).1 ∈ U := by
    apply hx
    change x + p.1 • n ∈ closedBall x ε
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,
      Real.norm_of_nonneg hz]
    exact hpe
  obtain ⟨hd,hb,hc⟩ := gapFrame_bounds A
  have hnear : ‖(J p).2 - n‖ ≤ 1/2 :=
    (gap_area_bounds hn i hd hb hc hz hza hξ he).1.trans (by linarith only [he])
  obtain ⟨hl,hu'⟩ := gap_norm_band hn hnear
  have hreg : ContDiffAt ℝ 3 G (J p) :=
    hg _ hy _ (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl))
  obtain ⟨h₁,h₂,h₃⟩ := gap_derivative_bounds_of_homogeneous ho hy hh hg (hu _ hy) hl hu'
  have h₀ := nh_ambient_value hreg (hh _ hy) hL h₁ hu'
  have hscale : 16*L ≤ 32*L := by linarith only [hL]
  exact ⟨hreg.comp p hj.contDiffAt,nh_jet_comp hj hreg (hbd p hp') h₀
    (h₁.trans hscale) (h₂.trans hscale) (h₃.trans hscale)⟩

end RemovableSingularityLean.OneSidedCurvature
