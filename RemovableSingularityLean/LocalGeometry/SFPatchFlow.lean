/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneVariation
import RemovableSingularityLean.LocalGeometry.AVFlow
import RemovableSingularityLean.LocalGeometry.AVUniform
import RemovableSingularityLean.RemovalCriteria.PlaneGlobalFlow

/-!
# Inverse maps for the given variation

§2. Uniqueness identifies any measured flow with the
regular flow of the compactly supported C¹ field near zero. Reversing
time supplies the inverse on that same interval.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Metric
open scoped Bundle ContDiff Manifold Topology RealInnerProductSpace

local notation "I₃" => 𝓘(ℝ, E3)

open RemovalCriteria

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {X : (x : N) → TangentSpace I₃ x} {ε : ℝ} {Φ : ℝ → N → N}

/-- The given flow is locally a family of C¹ diffeomorphisms. -/
theorem sf_flow_regular
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hk : IsCompact (closure {x | X x ≠ 0})) (hε : 0 < ε) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiff I₃ I₃ 1 (Φ t) ∧ ContMDiff I₃ I₃ 1 (Φ (-t)) ∧
      Function.LeftInverse (Φ (-t)) (Φ t) ∧ Function.RightInverse (Φ (-t)) (Φ t) := by
  obtain ⟨δ,Ψ,hδ,hΨ,hg,hC⟩ := plane_global_flow hX hk
  have he := variation_flow_eq hX hε hδ h₀ hΨ hf hg
  have hp := lt_min hε hδ
  have h (t) (ht : t ∈ Ioo (-(min ε δ)) (min ε δ)) :
      ContMDiff I₃ I₃ 1 (Φ t) ∧ Function.LeftInverse (Φ (-t)) (Φ t) := by
    refine ⟨?_,variation_flow_leftInverse hX h₀ hf
      (Ioo_subset_Ioo (neg_le_neg (min_le_left ε δ)) (min_le_left ε δ) ht)⟩
    rw [he ht]
    exact hC t (Ioo_subset_Ioo (neg_le_neg (min_le_right ε δ)) (min_le_right ε δ) ht)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hp) hp] with t ht
  have h' := h (-t) ⟨neg_lt_neg ht.2,neg_lt.mp ht.1⟩
  rw [neg_neg] at h'
  exact ⟨(h t ht).1,h'.1,(h t ht).2,h'.2⟩

end RemovableSingularityLean.LocalGeometry
