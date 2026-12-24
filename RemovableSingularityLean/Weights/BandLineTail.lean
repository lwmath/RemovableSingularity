/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSameLabels
public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extending the normal height field to inactive atoms on a line

§6. On each side continue the field by the value at the
outermost normal label. No normal germ beyond the chart cutoff is used.
The endpoint fractions in the two counts are at most three quarters.
-/

public section

namespace RemovableSingularityLean.Weights

open Real OrderedLine OneSidedCurvature LocalGeometry RemovalCriteria

private theorem band_line_tail {s : Finset ℝ} {Y : ℝ → E3} {d A C T : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hs : ∀ t ∈ s, 0 < t ∧ t ≤ T ∧ d * ‖Y t‖ ≤ A)
    (hg : ∀ v ∈ s, ∀ w ∈ s, v < w → d * ‖Y w - Y v‖ ≤ C * |log (v/w)|) :
    ∃ Z : ℝ → E3, (∀ t ∈ s, Z t = Y t) ∧ (∀ t, d * ‖Z t‖ ≤ A) ∧
      ∀ v w : ℝ, (v ∈ s ∨ T < v) → (w ∈ s ∨ T < w) → v ≤ w →
        d * ‖Z w - Z v‖ ≤ C * |log (v/w)| := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨m,hm,hmax⟩ := s.exists_max_image id hn
    have H (v) (hv : v ∈ s) (w : ℝ) (hw : m ≤ w) :
        d * ‖Y m - Y v‖ ≤ C * |log (v/w)| := by
      have hv' := (hs v hv).1
      have hm' := (hs m hm).1
      rcases (show v ≤ m from hmax v hv).eq_or_lt with rfl|hlt
      · rw [sub_self,norm_zero,mul_zero]
        positivity
      refine (hg v hv m hm hlt).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [log_div hv'.ne' hm'.ne',log_div hv'.ne' (hm'.trans_le hw).ne',
        abs_sub_comm (log v),abs_of_nonneg (sub_nonneg.mpr (log_le_log hv' hlt.le))]
      rw [abs_sub_comm (log v)]
      exact (sub_le_sub (log_le_log hm' hw) (le_refl (log v))).trans (le_abs_self _)
    let Z := fun t => if t ∈ s then Y t else Y m
    refine ⟨Z,fun t ht => ite_eq_left ht,fun t => ?_,?_⟩
    · unfold Z
      split
      · exact (hs _ (by assumption)).2.2
      exact (hs _ hm).2.2
    intro v w hv hw hvw
    rcases hw with hw|hw
    · have hv' := hv.resolve_right (not_lt.mpr (hvw.trans (hs w hw).2.1))
      rw [show Z w = Y w from ite_eq_left hw,show Z v = Y v from ite_eq_left hv']
      rcases hvw.eq_or_lt with rfl|hlt
      · rw [sub_self,norm_zero,mul_zero]
        positivity
      exact hg v hv' w hw hlt
    rw [show Z w = Y m from ite_eq_right (fun h => hw.not_ge (hs w h).2.1)]
    by_cases h : v ∈ s
    · rw [show Z v = Y v from ite_eq_left h]
      exact H v h w ((hs m hm).2.1.trans hw.le)
    rw [show Z v = Y m from ite_eq_right h,sub_self,norm_zero,mul_zero]
    positivity
  refine ⟨fun _ => 0,fun _ ht => (hn ⟨_,ht⟩).elim,fun _ => by simpa using hA,?_⟩
  intro v w _ _ _
  rw [sub_self,norm_zero,mul_zero]
  positivity


/-- The extension is constant after the last normal hit on each side.
Only labels at distance at most T require a height germ. -/
theorem band_line_field {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
    {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {A C : ℝ}
    (hf : bandFrame S M δ i x p n s a) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    let T := bandLength (δ (i+1)*M)
    let d := relativeCurvatureRadius S x
    let Y := fun v => bandRaise x (bandHeightForm p a x v)
    (∀ v ∈ s, v ≠ 0 → d * ‖Y v‖ ≤ A) →
    (∀ v ∈ s, ∀ w ∈ s, 0 < v*w → |v| < |w| →
      d * ‖Y w - Y v‖ ≤ C * min 1 |log (|v|/|w|)|) →
    ∀ σ : ℝ, |σ| = 1 → ∃ Z : ℝ → E3,
      (∀ v : ℝ, 0 < v → σ*v ∈ s → Z v = Y (σ*v)) ∧
      (∀ t, d * ‖Z t‖ ≤ A) ∧
      ∀ v w : ℝ, 0 < v → 0 < w → (σ*v ∈ s ∨ T < v) → (σ*w ∈ s ∨ T < w) →
        d * ‖Z w - Z v‖ ≤ C * |log (v/w)| := by
  classical
  intro T d Y hY hLip σ hσ
  let U := (s.image fun y => |y|).filter fun t => 0 < t ∧ σ*t ∈ s
  have he (v : ℝ) (hv : 0 < v) : |σ*v| = v := by rw [abs_mul,hσ,one_mul,abs_of_pos hv]
  have hu (v) : v ∈ U ↔ 0 < v ∧ σ*v ∈ s := by
    unfold U
    rw [Finset.mem_filter]
    refine ⟨And.right,fun h => ⟨Finset.mem_image.mpr ⟨_,h.2,he _ h.1⟩,h⟩⟩
  have hs (v) (hv : v ∈ U) : 0 < v ∧ v ≤ T ∧ d * ‖Y (σ*v)‖ ≤ A := by
    obtain ⟨hv',hh⟩ := (hu v).mp hv
    have H := ((hf.2.2.2.2.2.2.2.2.1 _).mp hh).1
    rw [he _ hv'] at H
    exact ⟨hv',H,hY _ hh (abs_pos.mp (by rw [he _ hv']; exact hv'))⟩
  have hg (v) (hv : v ∈ U) (w) (hw : w ∈ U) (h : v < w) :
      d * ‖Y (σ*w) - Y (σ*v)‖ ≤ C * |log (v/w)| := by
    obtain ⟨hv',hv₀⟩ := (hu v).mp hv
    obtain ⟨hw',hw₀⟩ := (hu w).mp hw
    have hσ' : σ ≠ 0 := abs_pos.mp (by rw [hσ];norm_num)
    have hpos : 0 < σ*v*(σ*w) := by
      rw [mul_mul_mul_comm,← sq]
      exact mul_pos (sq_pos_of_ne_zero hσ') (mul_pos hv' hw')
    have H := hLip _ hv₀ _ hw₀ hpos
    rw [he _ hv',he _ hw'] at H
    exact (H h).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  obtain ⟨Z,hZ,hB,h⟩ := band_line_tail (Y := fun v => Y (σ*v)) hA hC hs hg
  refine ⟨Z,fun v hv hh => hZ _ ((hu _).mpr ⟨hv,hh⟩),hB,?_⟩
  intro v w hv hw hv' hw'
  have hv₀ := hv'.imp_left fun a => (hu _).mpr ⟨hv,a⟩
  have hw₀ := hw'.imp_left fun a => (hu _).mpr ⟨hw,a⟩
  rcases le_total v w with h'|h'
  · exact h v w hv₀ hw₀ h'
  rw [norm_sub_rev,show v/w = (w/v)⁻¹ by rw [inv_div],log_inv,abs_neg]
  exact h w v hw₀ hv₀ h'

theorem band_line_active {T t z v : ℝ} (u : Bias) (ht : 0 ≤ t) (hT : t ≤ T)
    (hz : -u.val*t ≤ z ∧ z ≤ (1-u.val)*t) (hv : |v-z| ≤ 1/4*|z|) :
    |v| ≤ 15/16*T := by
  have ha : |z| ≤ 3/4*T := by
    rw [abs_le]
    constructor <;> linarith only [hz.1,hz.2,hT,
      mul_le_mul_of_nonneg_right u.property.1 ht,mul_le_mul_of_nonneg_right u.property.2 ht]
  linarith only [abs_sub_abs_le_abs_sub v z,hv,ha]

end RemovableSingularityLean.Weights
