/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCutoff
public import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# An ambient representative of the weighted height test

§4. Positivity is only needed on the surface. An auxiliary
cutoff in the positive set has no effect on the restricted test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
open scoped ContDiff

theorem weight_cutoff {S U : Set E3} {χ H : E3 → ℝ} (hp : proper_in S U)
    (hc : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ U)
    (hn : ∀ x, 0 ≤ χ x) (hH : ∀ x ∈ S, 0 < H x)
    (hh : ∀ x ∈ S, ContDiffAt ℝ 1 H x) (r : ℝ) :
    ∃ u : E3 → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ tsupport χ ∧
      (∀ x, 0 ≤ u x) ∧ EqOn u (fun x => χ x * H x ^ r) S := by
  let V := {x | 0 < H x ∧ ContDiffAt ℝ 1 H x}
  have hm : S ∩ tsupport χ ⊆ interior V := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact ((hh x hx.1).continuousAt.eventually (lt_mem_nhds (hH x hx.1))).and
      ((hh x hx.1).eventually (by simp))
  obtain ⟨ρ,_,hρ,_,hr,h₀,h₁,_⟩ :=
    mass_cutoff (hp.isCompact_inter hk ht) isOpen_interior hm
  let u := fun x => χ x * (ρ x * H x ^ r)
  have ht' : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
  have hz (x) (hx : x ∉ tsupport ρ) : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [u, show ρ y = 0 from hy]
  refine ⟨u,contDiff_iff_contDiffAt.mpr ?_, hk.of_isClosed_subset (isClosed_tsupport u) ht',
    ht',?_,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport ρ
    · obtain ⟨hpos,hd⟩ := show x ∈ V from interior_subset (hr hx)
      exact hc.contDiffAt.mul (hρ.contDiffAt.mul (hd.rpow_const_of_ne hpos.ne'))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hz x hx)
  · intro x
    by_cases hx : x ∈ tsupport ρ
    · have hpos := (show x ∈ V from interior_subset (hr hx)).1
      exact mul_nonneg (hn x) (mul_nonneg (h₀ x).1 (Real.rpow_nonneg hpos.le _))
    exact (hz x hx).self_of_nhds.ge
  intro x hx
  by_cases hx' : x ∈ tsupport χ
  · simp [u,h₁ x ⟨hx,hx'⟩]
  simp [u,image_eq_zero_of_notMem_tsupport hx']

end RemovableSingularityLean.OneSidedCurvature
