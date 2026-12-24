/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
import RemovableSingularityLean.RemovalCriteria.PlaneLocalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# A common time interval for compactly supported variations

§1. Localize only near the compact support. Integral
curve uniqueness identifies the resulting maps near every initial point,
so their spatial C¹ regularity survives the pointwise choice of chart.
-/

public section

open Bundle Set Filter Metric
open scoped Bundle ContDiff Manifold Topology

namespace RemovableSingularityLean.RemovalCriteria

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {X : (x : N) → TangentSpace I₃ x}

theorem plane_global_flow
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0})) :
    ∃ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε ∧ Φ 0 = id ∧
      (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) ∧
      ∀ t ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ t) := by
  let K := closure {x | X x ≠ 0}
  let good := fun (r : ℝ) (Φ : ℝ → N → N) (x : N) =>
    Φ 0 x = x ∧ IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r, ContMDiffAt I₃ I₃ 1 (Φ t) x
  let A := {q : ℝ × N | ∃ (r : ℝ) (Φ : ℝ → N → N), q.1 < r ∧ ∀ᶠ y in 𝓝 q.2, good r Φ y}
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior A := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    obtain ⟨r,V,Φ,hr,ho,hx,hgood⟩ := plane_local_flow hX x
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (prod_mem_nhds (gt_mem_nhds hr) (ho.mem_nhds hx)) ?_)
    exact fun q hq => ⟨r,Φ,hq.1,(ho.eventually_mem hq.2).mono hgood⟩
  obtain ⟨U,W,hu,_,hu₀,hw,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hsub
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hu₀ (mem_singleton _)))
  have he (x : N) : ∃ Φ : ℝ → N → N, ∀ᶠ y in 𝓝 x, good δ Φ y := by
    by_cases hx : x ∈ K
    · have hδU : δ ∈ U := hd (by rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg hδ.le])
      obtain ⟨r,Φ,hr,hΦ⟩ := interior_subset (hprod
        (show (δ,x) ∈ U ×ˢ W from ⟨hδU,hw hx⟩))
      have hi := Ioo_subset_Ioo (neg_le_neg hr.le) hr.le
      exact ⟨Φ,hΦ.mono fun y hy => ⟨hy.1,hy.2.1.mono hi,fun t ht => hy.2.2 t (hi ht)⟩⟩
    · refine ⟨fun _ => id,?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hx)] with y hy
      have hy₀ : X y = 0 := Classical.byContradiction fun hn => hy (subset_closure hn)
      exact ⟨rfl,(isMIntegralCurve_const hy₀).isMIntegralCurveOn _,fun _ _ => contMDiffAt_id⟩
  choose Φ hΦ using he
  refine ⟨δ,fun t x => Φ x t x,hδ,funext fun x => (hΦ x).self_of_nhds.1,
    fun x => (hΦ x).self_of_nhds.2.1,?_⟩
  intro t ht x
  refine ((hΦ x).self_of_nhds.2.2 t ht).congr_of_eventuallyEq ?_
  filter_upwards [hΦ x] with y hy
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_neg_of_pos hδ,hδ⟩) hX
    (hΦ y).self_of_nhds.2.1 hy.2.1 ((hΦ y).self_of_nhds.1.trans hy.1.symm) ht

end RemovableSingularityLean.RemovalCriteria
