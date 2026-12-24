/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local flow law for the smooth approximations

§2. Compare the restarted trajectory with the original one
on the overlap of their time intervals. The two compact trajectory images
supply the Lipschitz bound in the uniqueness theorem.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → E} {Φ : ℝ → E → E} {T : ℝ} {S : Set E}

/-- Restarting at a small positive or negative time leaves the endpoint unchanged
for every target time strictly inside the common interval of existence. -/
theorem eventually_smooth_flow_law (hT : 0 < T) (ho : IsOpen S) (hV : ContDiff ℝ ∞ V)
    (h0 : ∀ x ∈ S, Φ 0 x = x)
    (hz : ∀ x ∈ S, IsIntegralCurveOn (fun s => Φ s x) (fun _ => V) (Icc (-T) T))
    {τ : ℝ} (ht : τ ∈ Ioo (-T) T) {x : E} (hx : x ∈ S) :
    ∀ᶠ r in 𝓝 (0 : ℝ), Φ (τ - r) (Φ r x) = Φ τ x := by
  have hzero : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT, hT⟩
  have hx' : ∀ᶠ r in 𝓝 (0 : ℝ), Φ r x ∈ S :=
    ((hz x hx).continuousOn.continuousAt (Icc_mem_nhds hzero.1 hzero.2)).eventually
      (ho.eventually_mem (by simpa only [h0 x hx] using hx))
  have ht' : ∀ᶠ r in 𝓝 (0 : ℝ), τ - r ∈ Ioo (-T) T :=
    (continuousAt_const.sub continuousAt_id).eventually
      (isOpen_Ioo.eventually_mem (by simpa only [Pi.sub_apply, id_eq, sub_zero] using ht))
  filter_upwards [isOpen_Ioo.eventually_mem hzero, hx', ht'] with r hr hs hτ
  let J := Ioo (max (-T) (-T - r)) (min T (T - r))
  have hJ (t : ℝ) : t ∈ J ↔ t ∈ Ioo (-T) T ∧ t + r ∈ Ioo (-T) T := by
    simp only [J, mem_Ioo, max_lt_iff, lt_min_iff, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    exact and_and_and_comm
  let f := fun t => Φ t (Φ r x)
  let g := fun t => Φ t x
  let K := (f '' Icc (-T) T) ∪ (g '' Icc (-T) T)
  have hc : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (hz _ hs).continuousOn).union
      (isCompact_Icc.image_of_continuousOn (hz x hx).continuousOn)
  have hV' : ContDiff ℝ 1 V := hV.of_le (by simp)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hV'.locallyLipschitz.locallyLipschitzOn
  have he : EqOn f (fun t => g (t + r)) J := by
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => K)
      (fun _ _ => hL) ((hJ 0).mpr ⟨hzero, by simpa only [zero_add] using hr⟩)
      ?_ ?_ (by rw [zero_add]; exact h0 _ hs)
    · intro t h
      have hm := ((hJ t).mp h).1
      exact ⟨((hz _ hs).isIntegralCurveAt (Icc_mem_nhds hm.1 hm.2)).hasDerivAt,
        Or.inl (mem_image_of_mem f (Ioo_subset_Icc_self hm))⟩
    · intro t h
      have hm := ((hJ t).mp h).2
      exact ⟨HasDerivAt.comp_add_const t r
        ((hz x hx).isIntegralCurveAt (Icc_mem_nhds hm.1 hm.2)).hasDerivAt,
        Or.inr (mem_image_of_mem g (Ioo_subset_Icc_self hm))⟩
  simpa only [sub_add_cancel] using
    he ((hJ (τ - r)).mpr ⟨hτ, by simpa only [sub_add_cancel] using ht⟩)

end RemovableSingularityLean.LocalGeometry
