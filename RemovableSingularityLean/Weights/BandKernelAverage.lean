/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandKernelSum

/-!
# The bias average of the kernel derivative at active entries
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_active_integrable {g : ℝ → Bias → ℝ} (T : ℝ)
    (hg : ∀ y ∈ s, y ≠ 0 → Integrable (g y) biasMeasure) :
    Integrable (fun u => ∑ y ∈ s with y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ),
      g y u) biasMeasure := by
  simp only [Finset.sum_filter, WithTop.coe_lt_coe]
  refine integrable_finsetSum _ fun y hy => ?_
  by_cases h : y = 0
  · simp only [h, ne_eq, not_true_eq_false, false_and, ite_false]
    exact integrable_const _
  simp only [ne_eq, h, not_false_eq_true, true_and]
  have hs : MeasurableSet {u : Bias | entryTime 0 y u < T} :=
    measurableSet_lt (measurable_entryTime 0 y) measurable_const
  refine ((hg y hy h).indicator hs).congr (Eventually.of_forall fun u => ?_)
  dsimp only
  split
  next hu => exact Set.indicator_of_mem hu _
  next hu => exact Set.indicator_of_notMem hu _

theorem band_kernel_average (hm : ∀ z ∈ s, 0 < m z) (h0 : (0 : ℝ) ∈ s)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < d) (hD : 0 < D) (hA : 0 < A)
    (hP : ∀ v w, |P v w| ≤ D * ‖v‖ * ‖w‖)
    (hY : ∀ b ∈ s, b ≠ 0 → d * ‖Y b‖ ≤ A)
    (hV : ∀ b ∈ s, d * ‖V b‖ ≤ B)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (ht : 0 < T) :
    let f := fun u => ∑ y ∈ s with y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ),
      ∫ q in Ioc 0 (m y), bandKernelTerm s m k θ P Y V y u q
    Integrable f biasMeasure ∧
      |∫ u, f u ∂biasMeasure| ≤ (∫ v, |deriv k v|) * (D*A*(B+A)/d^2) := by
  intro f
  constructor
  · refine band_active_integrable (g := fun y u =>
      ∫ q in Ioc 0 (m y), bandKernelTerm s m k θ P Y V y u q) T fun y hy hne => ?_
    exact (band_kernel_integrable hm h0 hk hs hy hne θ P Y V).1.integral_prod_left
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const
    ((∫ v, |deriv k v|) * (D*A*(B+A)/d^2))) ?_).trans_eq ?_
  · filter_upwards [ae_good_entries s 0 (WithTop.coe_pos.mpr ht)] with u hu
    refine (norm_sum_le _ _).trans (le_trans ?_
      (band_kernel_sum hm h0 hθ hθ' hd hD hA hP hY hV hk hs hu.1 T))
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  · rw [integral_const,probReal_univ,one_smul]

end RemovableSingularityLean.Weights
