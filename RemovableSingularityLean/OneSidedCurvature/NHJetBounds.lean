/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapFrame
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform derivatives of the normal graph jet

§2. The position enters by translation. The other coefficients
of the polynomial jet range over a compact set fixed by the shape bound.
Only derivatives in height and slope are taken.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric
open scoped ContDiff Matrix.Norms.Frobenius

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "V" => ℝ × E
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_partial_smooth {A X Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : A → X → Y} {k : ℕ∞ω}
    (hF : ContDiff ℝ (k+1) (Function.uncurry F)) :
    ContDiff ℝ k (Function.uncurry fun a => D (F a)) :=
  ContDiff.fderiv (f := fun z : A × X => F z.1)
    (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl

private theorem nh_jet_family {A X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] {F : A → X → Y}
    (hF : ContDiff ℝ 3 (Function.uncurry F)) (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : A, ‖a‖ ≤ M → ∀ p : X, ‖p‖ ≤ 1 →
      ‖D (F a) p‖ ≤ B ∧ ‖D (D (F a)) p‖ ≤ B ∧ ‖iteratedFDeriv ℝ 3 (F a) p‖ ≤ B := by
  have h₁ := nh_partial_smooth (F := F) (k := 2) hF
  have h₂ := nh_partial_smooth (F := fun a => D (F a)) (k := 1) h₁
  have h₃ := nh_partial_smooth (F := fun a => D (D (F a))) (k := 0) h₂
  have hk := (isCompact_closedBall (0 : A) M).prod (isCompact_closedBall (0 : X) 1)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (h₁.continuous.prodMk (h₂.continuous.prodMk h₃.continuous)).continuousOn
  refine ⟨max 1 B,le_max_left ..,?_⟩
  intro a ha p hp
  have h := (hB (a,p) ⟨mem_closedBall_zero_iff.mpr ha,mem_closedBall_zero_iff.mpr hp⟩).trans
    (le_max_right 1 B)
  rw [Prod.norm_mk,Prod.norm_mk,max_le_iff,max_le_iff] at h
  rw [← norm_iteratedFDeriv_fderiv (n := 2),← norm_iteratedFDeriv_fderiv (n := 1),
    norm_iteratedFDeriv_one]
  exact h

local notation "Params" => W × (E →L[ℝ] W) × (E →L[ℝ] E) × ℝ × ℝ

/-- Derivatives through order three of the position and area vector
are uniform over all frames, base points and bounded shapes. -/
theorem nh_jet_bounds {M : ℝ} (hM : 0 < M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x n : W) (i : E →ₗᵢ[ℝ] W) (A : Shape),
      ‖n‖ = 1 → ‖A‖ ≤ M →
      let J := gapJet x n i (gapFrameCofactor A) A.trace A.det
      ContDiff ℝ 3 J ∧ ∀ p : V, ‖p‖ ≤ 1 → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k J p‖ ≤ B ^ k := by
  let F : Params → V → W × W := fun a p =>
    (p.1 • a.1, (1 + p.1*a.2.2.2.1 + p.1^2*a.2.2.2.2) • a.1 -
      a.2.1 (p.2 + p.1 • a.2.2.1 p.2))
  have hF : ContDiff ℝ 3 (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  let L := 1 + 2*M + M^2
  obtain ⟨B,hB,hjet⟩ := nh_jet_family (F := F) hF L
  refine ⟨B,hB,?_⟩
  intro x n i A hn hA J
  let a : Params := (n,i.toContinuousLinearMap,gapFrameCofactor A,A.trace,A.det)
  have hlo : 1 ≤ L := by unfold L; linarith only [hM,sq_nonneg M]
  obtain ⟨hD,hb,hc⟩ := gapFrame_bounds A
  have ha : ‖a‖ ≤ L := by
    simp only [a,Prod.norm_mk,max_le_iff,Real.norm_eq_abs]
    refine ⟨hn.le.trans hlo,i.norm_toContinuousLinearMap_le.trans hlo,?_,?_,?_⟩
    · exact hD.trans (hA.trans (by unfold L; linarith only [hM,sq_nonneg M]))
    · exact hb.trans (by unfold L; linarith only [hA,sq_nonneg M])
    · exact hc.trans ((pow_le_pow_left₀ (norm_nonneg _) hA 2).trans
        (by unfold L; linarith only [hM]))
  have he : J = fun p => (x,(0 : W)) + F a p := by
    funext p
    simp only [J,F,a,gapJet,Prod.mk_add_mk,zero_add]
    rfl
  have hd : D J = D (F a) := by
    rw [he]
    exact funext fun _ => fderiv_const_add _
  refine ⟨by unfold J gapJet; fun_prop,?_⟩
  intro p hp k hk hk'
  have hu := hjet a ha p hp
  have hpow : B ≤ B^k := by
    simpa only [pow_one] using pow_le_pow_right₀ hB hk
  refine le_trans ?_ hpow
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · rw [norm_iteratedFDeriv_one,hd]
    exact hu.1
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,hd]
    exact hu.2.1
  · rw [← norm_iteratedFDeriv_fderiv (n := 2),hd,norm_iteratedFDeriv_fderiv]
    exact hu.2.2

end RemovableSingularityLean.OneSidedCurvature
