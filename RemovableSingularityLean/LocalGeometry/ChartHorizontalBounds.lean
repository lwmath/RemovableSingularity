/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.LocalGeometry.ChartHorizontal

/-!
# Mixed Euclidean slot derivatives

§2. Each horizontal or vertical derivative inserts
one unit direction into the iterated derivative of the joint integrand.
The pointwise expansion is local to the C³ locus.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter
open scoped Topology Manifold Bundle

variable {F : E3 × E3 → ℝ} {w : Fin 3 → E3} {f : SlotFunction E3}
  {k : ℕ} {m : Fin k → E3 × E3}

/-- An expansion of a slot expression at every C³ point of the joint integrand,
together with preservation of unit length for the inserted directions. -/
@[expose] def SlotExpansion (F : E3 × E3 → ℝ) (w : Fin 3 → E3)
    (f : SlotFunction E3) {k : ℕ} (m : Fin k → E3 × E3) : Prop :=
  (∀ p : E3 × E3, ContDiffAt ℝ 3 F p → f p.1 p.2 w = iteratedFDeriv ℝ k F p m) ∧
  ((∀ j, ‖w j‖ = 1) → ∀ i, ‖m i‖ = 1)

theorem SlotExpansion.base (F : E3 × E3 → ℝ) (w : Fin 3 → E3) :
    SlotExpansion F w (fun x n _ => F (x, n)) (k := 0) Fin.elim0 := by
  exact ⟨fun _ _ => (iteratedFDeriv_zero_apply _).symm, fun _ i => i.elim0⟩

private theorem slot_chain_rule {a : E3 → E3 × E3} {A : E3 →L[ℝ] E3 × E3}
    {x : E3} {g : E3 → ℝ} (ha : HasFDerivAt a A x) (hF : ContDiffAt ℝ 3 F (a x))
    (hg : ∀ y, ContDiffAt ℝ 3 F (a y) → g y = iteratedFDeriv ℝ k F (a y) m)
    (hk : k < 3) (v : E3) :
    fderiv ℝ g x v = iteratedFDeriv ℝ (k + 1) F (a x) (Fin.cons (A v) m) := by
  have heq : g =ᶠ[𝓝 x] (fun p => iteratedFDeriv ℝ k F p m) ∘ a := by
    filter_upwards [ha.continuousAt.eventually (hF.eventually (by simp))] with y hy
    exact hg y hy
  have hd := hF.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast hk)
  have hc := (hd.continuousMultilinear_apply_const m).hasFDerivAt.comp x ha
  rw [heq.fderiv_eq, hc.fderiv, hd.iteratedFDeriv_succ_apply_left', Fin.tail_cons, Fin.cons_zero]
  rfl

private theorem norm_cons_unit {v : E3 × E3} (hv : ‖v‖ = 1) (hm : ∀ i, ‖m i‖ = 1) :
    ∀ i, ‖(Fin.cons v m : Fin (k + 1) → E3 × E3) i‖ = 1 := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hv
  | succ i => simpa only [Fin.cons_succ] using hm i

/-- A horizontal derivative inserts a direction in the first factor. -/
theorem SlotExpansion.horizontal (h : SlotExpansion F w f m) (i : Fin 3) (hk : k < 3) :
    SlotExpansion F w (horizontal i f) (Fin.cons (w i, 0) m) := by
  constructor
  · rintro ⟨x, n⟩ hF
    rw [horizontal_euclidean]
    have ha := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const n x)
    exact slot_chain_rule (g := fun y => f y n w) (m := m) ha hF
      (fun y => h.1 (y, n)) hk (w i)
  · intro hw
    exact norm_cons_unit (by simp [Prod.norm_def, hw]) (h.2 hw)

/-- A vertical derivative inserts a direction in the second factor. -/
theorem SlotExpansion.vertical (h : SlotExpansion F w f m) (i : Fin 3) (hk : k < 3) :
    SlotExpansion F w (vertical i f) (Fin.cons (0, w i) m) := by
  constructor
  · rintro ⟨x, n⟩ hF
    rw [vertical_euclidean]
    have ha := (hasFDerivAt_const (𝕜 := ℝ) x n).prodMk (hasFDerivAt_id n)
    exact slot_chain_rule (g := fun z => f x z w) (m := m) ha hF
      (fun z => h.1 (x, z)) hk (w i)
  · intro hw
    exact norm_cons_unit (by simp [Prod.norm_def, hw]) (h.2 hw)

/-- Each evaluated slot expression is bounded by the joint operator norm. -/
theorem SlotExpansion.bound (h : SlotExpansion F w f m)
    {x n : E3} (hF : ContDiffAt ℝ 3 F (x, n)) (hw : ∀ j, ‖w j‖ = 1) :
    |f x n w| ≤ ‖iteratedFDeriv ℝ k F (x, n)‖ := by
  rw [h.1 (x, n) hF, ← Real.norm_eq_abs]
  simpa only [h.2 hw, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ k F (x, n)).le_opNorm m

private theorem nine_terms_le {a b c B a₀ a₁ b₀ b₁ b₂ c₀ c₁ c₂ c₃ : ℝ}
    (hB : 2 * a + 3 * b + 4 * c ≤ B)
    (ha₀ : a₀ ≤ a) (ha₁ : a₁ ≤ a)
    (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b) (hb₂ : b₂ ≤ b)
    (hc₀ : c₀ ≤ c) (hc₁ : c₁ ≤ c) (hc₂ : c₂ ≤ c) (hc₃ : c₃ ≤ c) :
    a₀ + a₁ + b₀ + b₁ + b₂ + c₀ + c₁ + c₂ + c₃ ≤ B := by
  calc
    _ ≤ a + a + b + b + b + c + c + c + c := by gcongr
    _ = 2 * a + 3 * b + 4 * c := by ring
    _ ≤ B := hB

/-- Joint derivative bounds imply H2 with its nine independent tuples of directions. -/
theorem mixed_derivatives_bounded_of_iteratedFDeriv {x n : E3} {B : ℝ}
    (hF : ContDiffAt ℝ 3 F (x, n))
    (hB : 2 * ‖iteratedFDeriv ℝ 1 F (x, n)‖ + 3 * ‖iteratedFDeriv ℝ 2 F (x, n)‖ +
      4 * ‖iteratedFDeriv ℝ 3 F (x, n)‖ ≤ B) :
    mixed_derivatives_bounded (N := E3) (fun y v => F (y, v)) x n B := by
  intro w hw
  let W : Fin 9 → Fin 3 → E3 := w
  have hW (i : Fin 9) (j : Fin 3) : ‖W i j‖ = 1 :=
    (norm_tangentSpace_vectorSpace (v := w i j)).symm.trans (hw i j)
  have h (i : Fin 9) := SlotExpansion.base F (W i)
  exact nine_terms_le hB
    (((h 0).horizontal 0 (by decide)).bound hF (hW 0))
    (((h 1).vertical 0 (by decide)).bound hF (hW 1))
    ((((h 2).horizontal 1 (by decide)).horizontal 0 (by decide)).bound hF (hW 2))
    ((((h 3).vertical 1 (by decide)).horizontal 0 (by decide)).bound hF (hW 3))
    ((((h 4).vertical 1 (by decide)).vertical 0 (by decide)).bound hF (hW 4))
    (((((h 5).horizontal 2 (by decide)).horizontal 1 (by decide)).horizontal 0
      (by decide)).bound hF (hW 5))
    (((((h 6).vertical 2 (by decide)).horizontal 1 (by decide)).horizontal 0
      (by decide)).bound hF (hW 6))
    (((((h 7).vertical 2 (by decide)).vertical 1 (by decide)).horizontal 0
      (by decide)).bound hF (hW 7))
    (((((h 8).vertical 2 (by decide)).vertical 1 (by decide)).vertical 0
      (by decide)).bound hF (hW 8))

end RemovableSingularityLean.LocalGeometry

end
