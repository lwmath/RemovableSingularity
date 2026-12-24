/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integration by parts with a kernel of bounded variation

Appendix. Freeze the kernel at the right endpoint on
each short interval. The error is at most the variation times the
integral of the norm of the derivative. The primitive of this norm is
uniformly continuous, so subdivision makes the total error arbitrarily
small. This proof includes kernels with jumps.
-/

public section

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {g H h : ℝ → E} {a b r t M ε : ℝ}

private theorem freeze_kernel (hrt : r ≤ t) (hv : BoundedVariationOn g (Set.Icc r t))
    (hi : IntegrableOn h (Set.Ioc r t))
    (hg : IntegrableOn (fun s => ⟪g s, h s⟫_ℝ) (Set.Ioc r t))
    (hH : (∫ s in Set.Ioc r t, h s) = H t - H r)
    (hM : ‖H r‖ ≤ M) (he : (∫ s in Set.Ioc r t, ‖h s‖) ≤ ε) :
    ‖(∫ s in Set.Ioc r t, ⟪g s, h s⟫_ℝ) - (⟪g t, H t⟫_ℝ - ⟪g r, H r⟫_ℝ)‖ ≤
      (eVariationOn g (Set.Icc r t)).toReal * (M + ε) := by
  let V := (eVariationOn g (Set.Icc r t)).toReal
  have hd (s : ℝ) (hs : s ∈ Set.Icc r t) : ‖g s - g t‖ ≤ V := by
    have h' := ENNReal.toReal_mono hv (eVariationOn.edist_le g hs (Set.right_mem_Icc.mpr hrt))
    rwa [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h'
  have hf : ‖(∫ s in Set.Ioc r t, ⟪g s, h s⟫_ℝ) - ⟪g t, H t - H r⟫_ℝ‖ ≤ V * ε := by
    rw [← hH, ← integral_inner hi, ← integral_sub hg (Integrable.const_inner (g t) hi)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (show 0 ≤ V from ENNReal.toReal_nonneg))
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((Integrable.norm hi).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hd s (Set.Ioc_subset_Icc_self hs)) (norm_nonneg _))
  have hr : ‖⟪g r - g t, H r⟫_ℝ‖ ≤ V * M :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hd r (Set.left_mem_Icc.mpr hrt)) hM
      (norm_nonneg _) ENNReal.toReal_nonneg)
  rw [show (∫ s in Set.Ioc r t, ⟪g s, h s⟫_ℝ) - (⟪g t, H t⟫_ℝ - ⟪g r, H r⟫_ℝ) =
    ⟪g r - g t, H r⟫_ℝ + ((∫ s in Set.Ioc r t, ⟪g s, h s⟫_ℝ) - ⟪g t, H t - H r⟫_ℝ) by
      rw [inner_sub_left, inner_sub_right]; ring, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hr hf)

private theorem variation_subdivide (hab : a ≤ b) (hv : BoundedVariationOn g (Set.Icc a b))
    (hi : IntegrableOn h (Set.Ioc a b))
    (hg : IntegrableOn (fun s => ⟪g s, h s⟫_ℝ) (Set.Ioc a b))
    (hH : ∀ r t, a ≤ r → r ≤ t → t ≤ b → (∫ s in Set.Ioc r t, h s) = H t - H r)
    (hM : ∀ s ∈ Set.Icc a b, ‖H s‖ ≤ M) (he : 0 < ε) :
    ‖(∫ s in Set.Ioc a b, ⟪g s, h s⟫_ℝ) - (⟪g b, H b⟫_ℝ - ⟪g a, H a⟫_ℝ)‖ ≤
      (eVariationOn g (Set.Icc a b)).toReal * (M + ε) := by
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi
  have hc := intervalIntegral.continuousOn_primitive_interval' hi'.norm
    (Set.left_mem_uIcc (a := a) (b := b))
  rw [Set.uIcc_of_le hab] at hc
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε he
  let err := fun r t => (∫ s in Set.Ioc r t, ⟪g s, h s⟫_ℝ) - (⟪g t, H t⟫_ℝ - ⟪g r, H r⟫_ℝ)
  let V := fun r t => (eVariationOn g (Set.Icc r t)).toReal
  have hshort (r t : ℝ) (hr : a ≤ r) (hrt : r ≤ t) (ht : t ≤ b) (hd : t - r < δ) :
      ‖err r t‖ ≤ V r t * (M + ε) := by
    have hst := Set.Ioc_subset_Ioc hr ht
    refine freeze_kernel hrt (hv.mono (Set.Icc_subset_Icc hr ht)) (hi.mono_set hst)
      (hg.mono_set hst) (hH r t hr hrt ht) (hM r ⟨hr, hrt.trans ht⟩) ?_
    have h := hmod t ⟨hr.trans hrt, ht⟩ r ⟨hr, hrt.trans ht⟩
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt)]; exact hd)
    rw [Real.dist_eq, intervalIntegral.integral_of_le (hr.trans hrt),
      intervalIntegral.integral_of_le hr, ← Set.Ioc_union_Ioc_eq_Ioc hr hrt,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (Integrable.norm (hi.mono_set (Set.Ioc_subset_Ioc le_rfl (hrt.trans ht))))
        (Integrable.norm (hi.mono_set hst)), add_sub_cancel_left] at h
    exact (le_abs_self _).trans h.le
  have hall (n : ℕ) (t : ℝ) (hat : a ≤ t) (ht : t ≤ b) (hd : t - a < n * δ) :
      ‖err a t‖ ≤ V a t * (M + ε) := by
    induction n generalizing t with
    | zero => simp only [Nat.cast_zero, zero_mul] at hd; linarith
    | succ n ih =>
      by_cases h : t - a < δ
      · exact hshort a t le_rfl hat ht h
      rw [Nat.cast_succ, add_mul, one_mul] at hd
      let r := (t - δ + (a + n * δ)) / 2
      let w := min t r
      have hw : a ≤ w := le_min hat (by unfold r; linarith only [h, hd])
      have hwt : w ≤ t := min_le_left _ _
      have hw' : w - a < n * δ := by
        have hwr : w ≤ r := min_le_right _ _
        unfold r at hwr
        linarith only [hd, hwr]
      have htw : t - w < δ := by
        rw [sub_lt_comm]
        exact lt_min (sub_lt_self _ hδ) (by unfold r; linarith only [hd])
      have hv₁ := hv.mono (Set.Icc_subset_Icc le_rfl (hwt.trans ht))
      have hv₂ := hv.mono (Set.Icc_subset_Icc hw ht)
      have hV : V a t = V a w + V w t := by
        have hc := eVariationOn.Icc_add_Icc g hw hwt (Set.mem_univ w)
        simp only [Set.univ_inter] at hc
        unfold V
        rw [← hc, ENNReal.toReal_add hv₁ hv₂]
      have heq : err a t = err a w + err w t := by
        unfold err
        rw [← Set.Ioc_union_Ioc_eq_Ioc hw hwt,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hg.mono_set (Set.Ioc_subset_Ioc le_rfl (hwt.trans ht)))
            (hg.mono_set (Set.Ioc_subset_Ioc hw ht))]
        ring
      rw [heq, hV, add_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (ih _ hw (hwt.trans ht) hw') (hshort w t hw hwt ht htw))
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  exact hall n b hab le_rfl ((div_lt_iff₀ hδ).mp hn)

/-- Integration by parts with a bounded primitive vanishing at the
lower endpoint. The variation is over the closed interval. -/
theorem norm_integral_inner_le_variation (hab : a ≤ b) (hv : BoundedVariationOn g (Set.Icc a b))
    (hi : IntegrableOn h (Set.Ioc a b))
    (hg : IntegrableOn (fun s => ⟪g s, h s⟫_ℝ) (Set.Ioc a b))
    (hH : ∀ r t, a ≤ r → r ≤ t → t ≤ b → (∫ s in Set.Ioc r t, h s) = H t - H r)
    (hM : ∀ s ∈ Set.Icc a b, ‖H s‖ ≤ M) (h0 : H a = 0) :
    ‖∫ s in Set.Ioc a b, ⟪g s, h s⟫_ℝ‖ ≤
      ((eVariationOn g (Set.Icc a b)).toReal + ‖g b‖) * M := by
  let V := (eVariationOn g (Set.Icc a b)).toReal
  have he : ‖(∫ s in Set.Ioc a b, ⟪g s, h s⟫_ℝ) - ⟪g b, H b⟫_ℝ‖ ≤ V * M := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ V
    have h := variation_subdivide hab hv hi hg hH hM hε
    rw [h0, inner_zero_right, sub_zero, mul_add] at h
    exact h.trans (add_le_add_right hεδ.le _)
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM b ⟨hab, le_rfl⟩)
      (norm_nonneg _))))

omit [InnerProductSpace ℝ E] in
private theorem interval_deriv_finite {F : ℝ → E} [NormedSpace ℝ E]
    (S : Finset ℝ) (hab : a ≤ b) (hc : ContinuousOn F (Set.Icc a b))
    (hi : IntegrableOn h (Set.Ioc a b))
    (hd : ∀ s ∈ Set.Ioo a b, s ∉ S → HasDerivAt F (h s) s) :
    (∫ s in Set.Ioc a b, h s) = F b - F a := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun s hs => hd s hs (Finset.notMem_empty s))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)
  | @insert c S _ ih =>
    by_cases h : c ∈ Set.Ioo a b
    · have h₁ := ih h.1.le (hc.mono (Set.Icc_subset_Icc le_rfl h.2.le))
        (hi.mono_set (Set.Ioc_subset_Ioc le_rfl h.2.le)) (fun s hs hs' => hd s
          ⟨hs.1, hs.2.trans h.2⟩ (fun h => (Finset.mem_insert.mp h).elim hs.2.ne hs'))
      have h₂ := ih h.2.le (hc.mono (Set.Icc_subset_Icc h.1.le le_rfl))
        (hi.mono_set (Set.Ioc_subset_Ioc h.1.le le_rfl)) (fun s hs hs' => hd s
          ⟨h.1.trans hs.1, hs.2⟩ (fun h => (Finset.mem_insert.mp h).elim hs.1.ne' hs'))
      rw [← Set.Ioc_union_Ioc_eq_Ioc h.1.le h.2.le,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi.mono_set (Set.Ioc_subset_Ioc le_rfl h.2.le))
          (hi.mono_set (Set.Ioc_subset_Ioc h.1.le le_rfl)), h₁, h₂, add_comm, sub_add_sub_cancel]
    · exact ih hab hc hi fun s hs hs' => hd s hs
        (fun hi => (Finset.mem_insert.mp hi).elim (fun he => h (he ▸ hs)) hs')

/-- The primitive version applies in particular to step data, for which
the derivative identity may fail at the finitely many cell boundaries. -/
theorem norm_integral_inner_le_variation_of_deriv (hab : a ≤ b)
    (hv : BoundedVariationOn g (Set.Icc a b))
    (hi : IntegrableOn h (Set.Ioc a b))
    (hg : IntegrableOn (fun s => ⟪g s, h s⟫_ℝ) (Set.Ioc a b))
    (hc : ContinuousOn H (Set.Icc a b)) (S : Finset ℝ)
    (hd : ∀ s ∈ Set.Ioo a b, s ∉ S → HasDerivAt H (h s) s)
    (hM : ∀ s ∈ Set.Icc a b, ‖H s‖ ≤ M) (h0 : H a = 0) :
    ‖∫ s in Set.Ioc a b, ⟪g s, h s⟫_ℝ‖ ≤
      ((eVariationOn g (Set.Icc a b)).toReal + ‖g b‖) * M := by
  refine norm_integral_inner_le_variation hab hv hi hg ?_ hM h0
  intro r t hr hrt ht
  exact interval_deriv_finite S hrt (hc.mono (Set.Icc_subset_Icc hr ht))
    (hi.mono_set (Set.Ioc_subset_Ioc hr ht))
    fun s hs => hd s ⟨hr.trans_lt hs.1, hs.2.trans_le ht⟩

end RemovableSingularityLean.OrderedLine
