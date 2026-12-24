/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbEdgeProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing contributions of a single moving atom

At fixed fraction of admitted mass, the delayed side has at least
the old preceding labels. The increase of admitted mass, up to a
factor `exp δ`, is recorded by `τ`. The decay of the comparison
density absorbs this increase and the change in the partial mean.
-/

public section

open Real

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L J θ δ τ C v₁ v₂ d₁ d₂ σ₁ σ₂ m₁ m₂ t₁ t₂ : ℝ} {R : ℝ → ℝ} {Z₁ Z₂ : E}

private theorem edgeProfile_ratio (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 5)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h : log d₂ - log d₁ ≤ 5 * δ - τ / 2) :
    (1 + τ / 2) * d₂ ≤ (1 + 10 * δ) * d₁ := by
  have he : exp (5 * δ) ≤ 1 + 10 * δ := by
    have hg : 0 ≤ 5 * δ := by positivity
    have hh := abs_exp_sub_one_le (x := 5 * δ)
      (by rw [abs_of_nonneg hg]; linarith only [hδ'])
    rw [abs_of_nonneg hg] at hh
    linarith only [(abs_le.mp hh).2]
  have h₀ : exp (τ / 2) * d₂ ≤ exp (5 * δ) * d₁ := by
    rw [← log_le_log_iff (mul_pos (exp_pos _) hd₂) (mul_pos (exp_pos _) hd₁),
      log_mul (exp_pos _).ne' hd₂.ne', log_mul (exp_pos _).ne' hd₁.ne', log_exp, log_exp]
    linarith only [h]
  exact (mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp _) hd₂.le).trans
    (h₀.trans (mul_le_mul_of_nonneg_right he hd₁.le))

private theorem edgeContribution_decrease (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 5)
    (hτ : 0 ≤ τ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (h : log d₂ - log d₁ ≤ 5 * δ - τ / 2)
    (hv : |v₁ - v₂| ≤ τ + 6 * δ) (hC : 0 ≤ C)
    (hR : ∀ a, |R a| ≤ C) (hLip : ∀ a b, |R a - R b| ≤ C * |a - b|)
    (hZ₁ : ‖Z₁‖ ≤ 2) (hZ : ‖Z₁ - Z₂‖ ≤ 2 * τ) :
    ‖(d₁ * R v₁) • Z₁ - (d₂ * R v₂) • Z₂‖ ≤
      10 * C * ((1 + 16 * δ) * d₁ - d₂) := by
  let A := (1 + 10 * δ) * d₁ - d₂
  have he := edgeProfile_ratio hδ hδ' hd₁ hd₂ h
  have hτ' : τ * d₂ ≤ 2 * A := by unfold A; linarith only [he]
  have hA : 0 ≤ A := by linarith only [hτ', mul_nonneg hτ hd₂.le]
  have h₂ : d₂ ≤ 3 * d₁ := by
    unfold A at hA
    linarith only [hA, mul_le_mul_of_nonneg_right hδ' hd₁.le]
  have hd : |d₁ - d₂| ≤ A + 10 * δ * d₁ := by
    have h₀ : 0 ≤ δ * d₁ := mul_nonneg hδ hd₁.le
    unfold A at hA ⊢
    exact abs_le.mpr ⟨by linarith only [hA], by linarith only [h₀]⟩
  have h₃ : |d₁ * R v₁ - d₂ * R v₂| ≤
      (A + 10 * δ * d₁) * C + d₂ * (C * (τ + 6 * δ)) := by
    refine (abs_sub_le _ (d₂ * R v₁) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos hd₂]
    exact add_le_add (mul_le_mul hd (hR _) (abs_nonneg _) ((abs_nonneg _).trans hd))
      (mul_le_mul_of_nonneg_left ((hLip _ _).trans (mul_le_mul_of_nonneg_left hv hC)) hd₂.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((d₂ * R v₂) • Z₁) _).trans ?_
  rw [← sub_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul d₂, abs_of_pos hd₂]
  refine (add_le_add (mul_le_mul h₃ hZ₁ (norm_nonneg _) ((abs_nonneg _).trans h₃))
    (mul_le_mul (mul_le_mul_of_nonneg_left (hR _) hd₂.le) hZ (norm_nonneg _)
      (mul_nonneg hd₂.le hC))).trans ?_
  have h₄ := mul_le_mul_of_nonneg_left hτ' hC
  have h₅ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC hδ)
  unfold A at h₄ ⊢
  linarith only [h₄, h₅, mul_nonneg (mul_nonneg hC hδ) hd₁.le]

/-- The density after changing variables to the admitted fraction
of a single atom. -/
@[expose] noncomputable def fractionalDensity (k : ℝ → ℝ) (θ m σ t : ℝ) : ℝ :=
  m * (k (-log (σ * t ^ θ)) / σ)

/-- Comparison when the preceding mass can only increase up to
a factor of `exp δ`. The two vectors can be constant, or can record
the difference of the incoming value and the interpolated mean. -/
theorem norm_fractionalDensity_sub_le
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 5) (hJ : 1 ≤ J) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ht : |log t₂ - log t₁| ≤ 5 * δ) (hm : log m₂ - log m₁ ≤ δ)
    (hσ : log σ₁ - log σ₂ ≤ δ) (L : ℝ) (hC : 0 ≤ C)
    (hR : ∀ a, |R a| ≤ C) (hLip : ∀ a b, |R a - R b| ≤ C * |a - b|)
    (hZ₁ : ‖Z₁‖ ≤ 2) (hZ : ‖Z₁ - Z₂‖ ≤ 2 * (log σ₂ - log σ₁ + δ)) :
    let g := edgeProfile L J
    let k := fun z => g z * R z
    ‖fractionalDensity k θ m₁ σ₁ t₁ • Z₁ - fractionalDensity k θ m₂ σ₂ t₂ • Z₂‖ ≤
      10 * C * ((1 + 16 * δ) * fractionalDensity g θ m₁ σ₁ t₁ -
        fractionalDensity g θ m₂ σ₂ t₂) := by
  intro g k
  let v₁ := -log (σ₁ * t₁ ^ θ)
  let v₂ := -log (σ₂ * t₂ ^ θ)
  let τ := log σ₂ - log σ₁ + δ
  have hτ : 0 ≤ τ := by unfold τ; linarith only [hσ]
  have htime := (mul_le_mul_of_nonneg_left ht hθ.le).trans
    (mul_le_of_le_one_left (show 0 ≤ 5 * δ by positivity) hθ')
  rw [← abs_of_pos hθ, ← abs_mul] at htime
  have hv : |v₁ - v₂| ≤ τ + 6 * δ := by
    unfold v₁ v₂
    rw [log_mul hσ₁.ne' (rpow_pos_of_pos ht₁ _).ne', log_rpow ht₁,
      log_mul hσ₂.ne' (rpow_pos_of_pos ht₂ _).ne', log_rpow ht₂]
    unfold τ at hτ ⊢
    exact abs_le.mpr ⟨by linarith only [hτ, (abs_le.mp htime).1],
      by linarith only [(abs_le.mp htime).2, hδ]⟩
  have hg (v : ℝ) : 0 < g v := edgeProfile_pos (zero_lt_one.trans_le hJ) L v
  have hlog :
      log (fractionalDensity g θ m₂ σ₂ t₂) - log (fractionalDensity g θ m₁ σ₁ t₁) ≤
        5 * δ - τ / 2 := by
    have hh : log (g v₂) - log (g v₁) ≤ |v₁ - v₂| / 2 := by
      rw [abs_sub_comm]
      exact log_edgeProfile_le hJ L v₁ v₂
    change log (m₂ * (g v₂ / σ₂)) - log (m₁ * (g v₁ / σ₁)) ≤ _
    rw [log_mul hm₂.ne' (div_pos (hg v₂) hσ₂).ne', log_div (hg v₂).ne' hσ₂.ne',
      log_mul hm₁.ne' (div_pos (hg v₁) hσ₁).ne', log_div (hg v₁).ne' hσ₁.ne']
    unfold τ at hv ⊢
    linarith only [hm, hh, hv]
  have h₁ : fractionalDensity k θ m₁ σ₁ t₁ = fractionalDensity g θ m₁ σ₁ t₁ * R v₁ := by
    unfold fractionalDensity k v₁
    ring
  have h₂ : fractionalDensity k θ m₂ σ₂ t₂ = fractionalDensity g θ m₂ σ₂ t₂ * R v₂ := by
    unfold fractionalDensity k v₂
    ring
  rw [h₁, h₂]
  exact edgeContribution_decrease hδ hδ' hτ
    (mul_pos hm₁ (div_pos (hg v₁) hσ₁)) (mul_pos hm₂ (div_pos (hg v₂) hσ₂))
    hlog hv hC hR hLip hZ₁ hZ

end RemovableSingularityLean.OrderedLine
