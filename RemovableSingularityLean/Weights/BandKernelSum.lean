/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandKernelCost
public import RemovableSingularityLean.Weights.BandKernelIntegrable
public import RemovableSingularityLean.OrderedLine.PerturbDropSum
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Positivity

/-!
# Summing the absolute kernel cost over the disjoint jump levels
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

theorem band_kernel_sum (hm : ∀ z ∈ s, 0 < m z) (h0 : (0 : ℝ) ∈ s)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < d) (hD : 0 < D) (hA : 0 < A)
    (hP : ∀ v w, |P v w| ≤ D * ‖v‖ * ‖w‖)
    (hY : ∀ b ∈ s, b ≠ 0 → d * ‖Y b‖ ≤ A)
    (hV : ∀ b ∈ s, d * ‖V b‖ ≤ B)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    {u : Bias} (hu : Set.InjOn (fun b => entryTime 0 b u) s) (T : ℝ) :
    (∑ y ∈ s with y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ),
      ∫ q in Ioc 0 (m y), |bandKernelTerm s m k θ P Y V y u q|) ≤
      (∫ v, |deriv k v|) * (D*A*(B+A)/d^2) := by
  let g := fun v => |deriv k v|
  have hg : Continuous g := (hk.continuous_deriv le_rfl).abs
  have hs' : Function.support g ⊆ Icc (L-J) (L+J) := by
    intro v hv
    exact support_deriv_subset.trans (closure_minimal hs isClosed_Icc)
      (show deriv k v ≠ 0 from fun e => hv (by simp [g,e]))
  have hi : Integrable g := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs')
  let R := s.filter (fun y => y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ))
  have hr : R ⊆ s := Finset.filter_subset _ _
  have hn : (0 : ℝ) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hb : 0 ≤ B := (mul_nonneg hd.le (norm_nonneg _)).trans (hV 0 h0)
  have he := sum_entryDrop_le hm h0 hr hn hg hi (fun v => abs_nonneg _) hθ T
    (hu.mono (show (R : Set ℝ) ⊆ s from fun _ h => hr h))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he
    (show 0 ≤ D*A*(B+A)/d^2 by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨hy,hne,ht⟩ := Finset.mem_filter.mp hy
  rw [entryDrop,ite_eq_left (WithTop.coe_lt_coe.mp ht),← integral_mul_const]
  have hki := (band_kernel_integrable hm h0 hk hs hy hne θ P Y V).2 u
  have hei := (integrable_entryDensity hm h0 θ hg hs' hne).2 u
  exact setIntegral_mono_on (Integrable.abs hki) (Integrable.mul_const hei _) measurableSet_Ioc
    (fun q hq => band_kernel_cost hm h0 hθ hθ' hd hD hA hP hY hV hy hne u hq.1.le)

end RemovableSingularityLean.Weights
