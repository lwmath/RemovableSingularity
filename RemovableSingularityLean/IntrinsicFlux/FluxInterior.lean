/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness in the interior of a minimizing ray

§5. Every active upper support touches the affine radius
along the ray at an interior time. Equality of directional derivatives
and unit lengths identifies its gradient with the ray velocity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "G" => gapBaseGradient

theorem flux_interior {S : Set E3} {γ : ℝ → E3} {v : E3} {t : ℝ} {s : E3 → ℝ}
    {C : Set (E3 → ℝ)} (hs : embedded_surface S)
    (hγ : HasDerivAt γ v t) (hv : ‖v‖ = 1)
    (hline : ∀ᶠ r in 𝓝 t, γ r ∈ S ∧ s (γ r) = s (γ t) + (r - t))
    (hC : C.Finite)
    (huniq : ∀ u ∈ C, ∀ w ∈ C, u (γ t) = w (γ t) →
      G S u (γ t) = G S w (γ t) → u = w)
    (hloc : ∀ᶠ y in 𝓝[S] (γ t), (∃ u ∈ C, s y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ s y ≤ u y) :
    ∃ u ∈ C, G S u (γ t) = v ∧
      ∀ᶠ y in 𝓝[S] (γ t), s y = u y ∧ ∀ w ∈ C, s y = w y → w = u := by
  have hx := hline.self_of_nhds.1
  obtain ⟨⟨u,huc,he⟩,hc⟩ := hloc.self_of_nhdsWithin hx
  have ht : Tendsto γ (𝓝 t) (𝓝[S] (γ t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt, hline.mono fun _ h => h.1⟩
  have htan := flux_tangent hs (x := γ t) (v := v) ⟨γ,t,rfl,hγ,hline.mono fun _ h => h.1⟩
  obtain ⟨g, hg⟩ := hs _ hx
  obtain ⟨_, hn, _, ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp), SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at htan
  have hactive (w) (hw : w ∈ C) (hwe : s (γ t) = w (γ t)) : G S w (γ t) = v := by
    obtain ⟨hd, hnorm, _⟩ := hc w hw
    have hdiff := hd.differentiableAt (by decide)
    have hmin : IsLocalMin (fun r => w (γ r) - r) t := by
      filter_upwards [hline, ht.eventually hloc] with r hr hloc'
      change w (γ t) - t ≤ w (γ r) - r
      linarith only [hwe, hr.2, (hloc'.2 w hw).2.2]
    have hder := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero
      ((hdiff.hasFDerivAt.comp_hasDerivAt t hγ).sub (hasDerivAt_id' t)))
    have hvw : ⟪G S w (γ t), v⟫ = 1 := by
      rw [higher_gradient_local hs hx hg hdiff, inner_sub_left, real_inner_smul_left, htan,
        mul_zero, sub_zero, inner_gradient_left, hder]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply (sq_eq_zero_iff).mp
    rw [norm_sub_sq_real, hnorm, hv, hvw]
    norm_num
  have hu := hactive u huc he
  have hsingle : ∀ᶠ y in 𝓝[S] (γ t), ∀ w ∈ C, s y = w y → w = u := by
    refine (eventually_all_finite hC).mpr fun w hw => ?_
    rcases (hc w hw).2.2.eq_or_lt with h|h
    · exact Eventually.of_forall fun _ _ => huniq w hw u huc (h.symm.trans he)
        ((hactive w hw h).trans hu.symm)
    rw [he] at h
    have hh := (hc u huc).1.continuousAt.eventually_lt (hc w hw).1.continuousAt h
    filter_upwards [hloc,nhdsWithin_le_nhds hh] with y hmy hlt hwy
    exact (hlt.not_ge (hwy.symm.trans_le (hmy.2 u huc).2.2)).elim
  refine ⟨u,huc,hu,?_⟩
  filter_upwards [hloc,hsingle] with y hmy hy
  obtain ⟨w,hw,he'⟩ := hmy.1
  exact ⟨(hy w hw he') ▸ he',hy⟩

end RemovableSingularityLean.IntrinsicFlux
