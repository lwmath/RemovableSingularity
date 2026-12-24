/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbMean
public import RemovableSingularityLean.OrderedLine.PerturbVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Perturbation bound for the interior average

The two interval levels each lie below the shortened level of the
other configuration. Hence the kernel variation and the unmatched
normalized mass are controlled by two level increments. Integration
over all lengths charges each level by at most `δ` on either side.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι} {i : ι} {p q : ι → ℝ} {m n k : ℝ → ℝ} {V W : ℝ → E}
  {δ θ t β L J : ℝ}

private theorem perturbDensity_increment_le (hk : ContDiff ℝ 1 k) (hp : ∀ v, 0 ≤ k v)
    (hi : Integrable (perturbDensity k)) {a a' b b' : ℝ}
    (haa : a ≤ a') (hbb : b ≤ b') (hab : a ≤ b') (hba : b ≤ a') :
    let P := cumulative (perturbDensity k)
    (k b - k a) + 2 * (k a * (1 - exp (a - a'))) ≤
      3 * ((P a' - P a) + (P b' - P b)) := by
  intro P
  have hm : Monotone P := by
    intro v w h
    exact integral_mono_measure (Measure.restrict_mono (Set.Iic_subset_Iic.mpr h) le_rfl)
      (Eventually.of_forall (perturbDensity_nonneg hp)) hi.restrict
  have h₀ : k b - k a ≤ (P a' - P a) + (P b' - P b) := by
    rcases le_total a b with h | h
    · have h₁ : k b - k a ≤ P b - P a :=
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_sub_le_perturbDensity hk hp hi h)
      linarith only [h₁, hm hba, hm hbb]
    · have h₁ : k b - k a ≤ P a - P b :=
        (le_abs_self _).trans (abs_sub_le_perturbDensity hk hp hi h)
      linarith only [h₁, hm hab, hm haa]
  have h₂ : k a * (1 - exp (a - a')) ≤ P a' - P a :=
    normalized_loss_le_perturbDensity hk hp hi haa
  linarith only [h₀, h₂, hm hbb]

variable (hi : i ∈ s) (hp : Set.InjOn p s) (hq : Set.InjOn q s)
  (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hθ : 0 < θ) (hθ' : θ ≤ 1) (hδ : 0 ≤ δ)
  (hside : ∀ j ∈ s, p i < p j ↔ q i < q j)
  (hw : ∀ j ∈ s, |log (m (p j)) - log (n (q j))| ≤ δ)
  (hd : ∀ j ∈ s, j ≠ i → |log |p j - p i| - log (|q j - q i|)| ≤ δ)
  (hk : ContDiff ℝ 1 k) (hk₀ : ∀ v, 0 ≤ k v)
  (hV : ∀ j ∈ s, ‖V (p j)‖ ≤ 1) (hVW : ∀ j ∈ s, V (p j) = W (q j))

include hi hp hq hm hn hθ hθ' hδ hside hw hd hk hk₀ hV hVW in
theorem norm_interiorIntegrand_sub_le (hg : Integrable (perturbDensity k))
    (u : Bias) (ht : 0 < t) :
    θ * ‖interiorIntegrand (s.image p) m k θ V (p i) u t -
      interiorIntegrand (s.image q) n k θ W (q i) u t‖ ≤
      3 * (θ / t * levelIncrement (s.image p) m (perturbDensity k) θ δ (p i) u t +
        θ / t * levelIncrement (s.image q) n (perturbDensity k) θ δ (q i) u t) := by
  have h₁ j hj := (abs_sub_le_iff.mp (hw j hj)).1
  have h₂ j hj := (abs_sub_le_iff.mp (hw j hj)).2
  have g₁ j hj h := (abs_sub_le_iff.mp (hd j hj h)).2
  have g₂ j hj h := (abs_sub_le_iff.mp (hd j hj h)).1
  have hs j hj := (hside j hj).symm
  have hp' := mem_image_of_mem p hi
  have hq' := mem_image_of_mem q hi
  have haa := intervalLevel_le_shortened hm hp' hθ hδ u ht
  have hbb := intervalLevel_le_shortened hn hq' hθ hδ u ht
  have hba := intervalLevel_perturb_le hi hp hq hm hn hθ hθ' hδ hside h₁ g₁ u ht
  have hab := intervalLevel_perturb_le hi hq hp hn hm hθ hθ' hδ hs h₂ g₂ u ht
  conv_lhs => lhs; rw [← div_mul_cancel₀ θ ht.ne']
  rw [mul_assoc, ← mul_add, mul_left_comm (3 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hθ.le ht.le)
  rcases le_total
    (k (intervalLevel (s.image p) m θ (p i) u t) / intervalMass (s.image p) m (p i) u t)
    (k (intervalLevel (s.image q) n θ (q i) u t) / intervalMass (s.image q) n (q i) u t)
      with h | h
  · exact (norm_interiorIntegrand_sub_of_coeff_le hi hp hq hm hn hθ hθ' hδ hside h₁ g₁
      hk₀ hV hVW u ht h).trans (perturbDensity_increment_le hk hk₀ hg haa hbb hab hba)
  · have hW : ∀ j ∈ s, ‖W (q j)‖ ≤ 1 := fun j hj => by rw [← hVW j hj]; exact hV j hj
    rw [norm_sub_rev, add_comm]
    exact (norm_interiorIntegrand_sub_of_coeff_le hi hq hp hn hm hθ hθ' hδ hs h₂ g₂
      hk₀ hW (fun j hj => (hVW j hj).symm) u ht h).trans
        (perturbDensity_increment_le hk hk₀ hg hbb haa hba hab)

variable [CompleteSpace E]

include hi hp hq hm hn hθ hθ' hδ hside hw hd hk hk₀ hV hVW in
/-- Uniform two-configuration comparison for the actual vector
interior average, with either truncation. -/
theorem interiorAverage_perturb (T : WithTop ℝ)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1) :
    ‖interiorAverage (s.image p) m k θ T V (p i) -
      interiorAverage (s.image q) n k θ T W (q i)‖ ≤
      6 * (1 + ∫ v, |deriv k v|) * δ := by
  let f := interiorIntegrand (s.image p) m k θ V (p i)
  let g := interiorIntegrand (s.image q) n k θ W (q i)
  let C := 6 * (1 + ∫ v, |deriv k v|) * δ
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hiD := integrable_perturbDensity hk hc
  have hpD := perturbDensity_nonneg hk₀
  have hmD := (continuous_perturbDensity hk).measurable
  have hD := integral_perturbDensity hk hc hone
  have hf := integrable_interiorIntegrand hm (mem_image_of_mem p hi) hθ hk.continuous hs V T
  have hg := integrable_interiorIntegrand hn (mem_image_of_mem q hi) hθ hk.continuous hs W T
  have h (u : Bias) : θ * ‖(∫ t in lengthRange T, f u t) - ∫ t in lengthRange T, g u t‖ ≤ C := by
    obtain ⟨h₁, h₁'⟩ := integral_levelIncrement_le hm (mem_image_of_mem p hi)
      hθ hδ u T hmD hiD hpD
    obtain ⟨h₂, h₂'⟩ := integral_levelIncrement_le hn (mem_image_of_mem q hi)
      hθ hδ u T hmD hiD hpD
    have hi₀ : IntegrableOn (fun t => f u t - g u t) (lengthRange T) := (hf.2 u).sub (hg.2 u)
    change θ * ‖(∫ t in lengthRange T, interiorIntegrand (s.image p) m k θ V (p i) u t) -
      ∫ t in lengthRange T, interiorIntegrand (s.image q) n k θ W (q i) u t‖ ≤ C
    rw [← integral_sub (hf.2 u) (hg.2 u)]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hθ.le).trans ?_
    rw [← integral_const_mul]
    refine (integral_mono_ae (hi₀.norm.const_mul θ) (((Integrable.add h₁ h₂).const_mul 3))
      ((ae_restrict_mem (measurableSet_lengthRange T)).mono fun _ ht =>
        norm_interiorIntegrand_sub_le hi hp hq hm hn hθ hθ' hδ hside hw hd hk hk₀ hV hVW
          hiD u ht.1)).trans ?_
    rw [integral_const_mul, integral_add' h₁ h₂]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
    unfold C
    rw [hD]
    ring
  have hu : Integrable (fun u => ∫ t in lengthRange T, f u t) biasMeasure :=
    hf.1.integral_prod_left
  have hv : Integrable (fun u => ∫ t in lengthRange T, g u t) biasMeasure :=
    hg.1.integral_prod_left
  change ‖θ • (∫ u, ∫ t in lengthRange T, f u t ∂volume ∂biasMeasure) -
    θ • (∫ u, ∫ t in lengthRange T, g u t ∂volume ∂biasMeasure)‖ ≤ C
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hθ.le, ← integral_sub hu hv]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hθ.le).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono ((hu.sub hv).norm.const_mul θ) (integrable_const C) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Along the path of labeled atoms, `H V` has Lipschitz constant
`6 (1 + ‖k'‖₁) β`, independent of the number and spacing of atoms. -/
theorem interiorAverage_path_le
    {D : Set ℝ} (hD : Convex ℝ D) {P : ℝ → ι → ℝ} {M : ℝ → ℝ → ℝ} {Z : ℝ → ℝ → E}
    (hi : i ∈ s) (hP : ∀ t ∈ D, Set.InjOn (P t) s)
    (hM : ∀ t ∈ D, ∀ z ∈ s.image (P t), 0 < M t z)
    (hside : ∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, P a i < P a j ↔ P b i < P b j)
    (hβ : 0 ≤ β)
    (hmass : ∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) D ∧
      ∀ t ∈ D, |derivWithin (fun t => log (M t (P t j))) D t| ≤ β)
    (hdist : ∀ j ∈ s, j ≠ i →
      DifferentiableOn ℝ (fun t => log |P t j - P t i|) D ∧
      ∀ t ∈ D, |derivWithin (fun t => log |P t j - P t i|) D t| ≤ β)
    (hZ : ∀ t ∈ D, ∀ j ∈ s, ‖Z t (P t j)‖ ≤ 1)
    (hfix : ∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, Z a (P a j) = Z b (P b j))
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (T : WithTop ℝ)
    (hk : ContDiff ℝ 1 k) (hk₀ : ∀ v, 0 ≤ k v)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    ‖interiorAverage (s.image (P a)) (M a) k θ T (Z a) (P a i) -
      interiorAverage (s.image (P b)) (M b) k θ T (Z b) (P b i)‖ ≤
      6 * (1 + ∫ v, |deriv k v|) * β * |a - b| := by
  have he {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f D ∧
      ∀ t ∈ D, |derivWithin f D t| ≤ β) : |f a - f b| ≤ β * |a - b| := by
    have h := hD.norm_image_sub_le_of_norm_derivWithin_le hf.1
      (C := β) (fun t ht => by rw [Real.norm_eq_abs]; exact hf.2 t ht) hb ha
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [mul_assoc (6 * _)]
  exact interiorAverage_perturb hi (hP a ha) (hP b hb) (hM a ha) (hM b hb) hθ hθ'
    (mul_nonneg hβ (abs_nonneg _)) (hside a ha b hb)
    (fun j hj => he (hmass j hj)) (fun j hj h => he (hdist j hj h))
    hk hk₀ (hZ a ha) (hfix a ha b hb) T hs hone

end RemovableSingularityLean.OrderedLine
