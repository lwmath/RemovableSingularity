/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbCrossing
public import RemovableSingularityLean.OrderedLine.PerturbSides
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Perturbations of the terminal remainder

We compare closed terminal intervals by shortening the old interval,
then bound the effect of this shortening by translating the cumulative
profiles on the two mass axes. This treats simultaneous terminal
switches without an assumption about the number of switching biases.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {ι : Type*} {s : Finset ι} {i : ι} {p q : ι → ℝ} {m n k : ℝ → ℝ}
  {δ θ L J β T C : ℝ}

variable (hi : i ∈ s) (hp : Set.InjOn p s) (hq : Set.InjOn q s)
  (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hδ : 0 ≤ δ) (hside : ∀ j ∈ s, p i < p j ↔ q i < q j)
  (ht : 0 < T) (hk : Continuous k) (hk₀ : ∀ v, 0 ≤ k v)
  (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
  (hJ : 1 ≤ J) (hC : 0 ≤ C) (hb : ∀ v, k v ≤ C / J)

include hi hp hq hm hn hδ hside ht hk hk₀ hs hJ hC hb in
private theorem integral_residualMass_perturb_one (θ : ℝ)
    (hw : ∀ j ∈ s, log (m (p j)) - log (n (q j)) ≤ δ)
    (hd : ∀ j ∈ s, j ≠ i → log |q j - q i| - log |p j - p i| ≤ δ) :
    (∫ u, residualMass (s.image q) n k θ T (q i) u ∂biasMeasure) -
      (∫ u, residualMass (s.image p) m k θ T (p i) u ∂biasMeasure) ≤ 25 * C * δ := by
  have hki : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have hJ' : 0 < J := zero_lt_one.trans_le hJ
  have h₁ : C / J ≤ C := (div_le_iff₀ hJ').mpr (le_mul_of_one_le_right hC hJ)
  have h₂ : C / J * (1 + 2 * J) ≤ 3 * C := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hJ']
    nlinarith only [mul_le_mul_of_nonneg_left hJ hC]
  refine (integral_residualMass_le_of_shortening hm (mem_image_of_mem p hi)
    hn (mem_image_of_mem q hi) hk hki hk₀ (L := L) (J := J) (fun _ h => hs h)
    hb θ ht hδ (div_nonneg hC hJ'.le) hJ'.le ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h₁, h₂]) hδ)
  intro u
  have h := intervalMass_le_perturbed hi hp hq hm hn zero_lt_one le_rfl hδ hside hw hd u
    (mul_pos (exp_pos (-δ)) ht).le
  rwa [div_one, ← mul_assoc (exp δ), ← exp_add, add_neg_cancel, exp_zero, one_mul] at h

include hi hp hq hm hn hδ hside ht hk hk₀ hs hJ hC hb in
/-- Uniform two-configuration comparison for the terminal expression
`∫ K(U(x,u,T)) du_*` in the perturbation lemma. -/
theorem integral_residualMass_perturb (θ : ℝ)
    (hw : ∀ j ∈ s, |log (m (p j)) - log (n (q j))| ≤ δ)
    (hd : ∀ j ∈ s, j ≠ i → |log |p j - p i| - log (|q j - q i|)| ≤ δ) :
    |(∫ u, residualMass (s.image p) m k θ T (p i) u ∂biasMeasure) -
      (∫ u, residualMass (s.image q) n k θ T (q i) u ∂biasMeasure)| ≤ 25 * C * δ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact integral_residualMass_perturb_one hi hq hp hn hm hδ (fun j hj => (hside j hj).symm)
      ht hk hk₀ hs hJ hC hb θ (fun j hj => (abs_sub_le_iff.mp (hw j hj)).2)
      (fun j hj h => (abs_sub_le_iff.mp (hd j hj h)).1)
  · exact integral_residualMass_perturb_one hi hp hq hm hn hδ hside
      ht hk hk₀ hs hJ hC hb θ (fun j hj => (abs_sub_le_iff.mp (hw j hj)).1)
      (fun j hj h => (abs_sub_le_iff.mp (hd j hj h)).2)

/-- Along any path with the stated logarithmic speed bounds,
the terminal averaged remainder is `25 C β`-Lipschitz. -/
theorem integral_residualMass_path_le
    {D : Set ℝ} (hD : Convex ℝ D) {P : ℝ → ι → ℝ} {M : ℝ → ℝ → ℝ}
    (hi : i ∈ s) (hP : ∀ t ∈ D, Set.InjOn (P t) s)
    (hM : ∀ t ∈ D, ∀ z ∈ s.image (P t), 0 < M t z)
    (hside : ∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, P a i < P a j ↔ P b i < P b j)
    (hβ : 0 ≤ β)
    (hmass : ∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) D ∧
      ∀ t ∈ D, |derivWithin (fun t => log (M t (P t j))) D t| ≤ β)
    (hdist : ∀ j ∈ s, j ≠ i →
      DifferentiableOn ℝ (fun t => log |P t j - P t i|) D ∧
      ∀ t ∈ D, |derivWithin (fun t => log |P t j - P t i|) D t| ≤ β)
    (θ : ℝ) (ht : 0 < T) (hk : Continuous k) (hk₀ : ∀ v, 0 ≤ k v)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hJ : 1 ≤ J) (hC : 0 ≤ C) (hb : ∀ v, k v ≤ C / J)
    {a b : ℝ} (ha : a ∈ D) (hb' : b ∈ D) :
    |(∫ u, residualMass (s.image (P a)) (M a) k θ T (P a i) u ∂biasMeasure) -
      (∫ u, residualMass (s.image (P b)) (M b) k θ T (P b i) u ∂biasMeasure)| ≤
        25 * C * β * |a - b| := by
  have he {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f D ∧
      ∀ t ∈ D, |derivWithin f D t| ≤ β) : |f a - f b| ≤ β * |a - b| := by
    have h := hD.norm_image_sub_le_of_norm_derivWithin_le hf.1
      (C := β) (fun t ht => by rw [Real.norm_eq_abs]; exact hf.2 t ht) hb' ha
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [mul_assoc (25 * C)]
  exact integral_residualMass_perturb hi (hP a ha) (hP b hb') (hM a ha) (hM b hb')
    (mul_nonneg hβ (abs_nonneg _)) (hside a ha b hb') ht hk hk₀ hs hJ hC hb θ
    (fun j hj => he (hmass j hj)) (fun j hj h => he (hdist j hj h))

end RemovableSingularityLean.OrderedLine
