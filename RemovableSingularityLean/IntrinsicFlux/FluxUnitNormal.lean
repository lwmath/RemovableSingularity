/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Velocity and acceleration in a local normal frame

Along a unit geodesic, the velocity is tangent and the acceleration
is normal. Lines through the origin in a normal chart realize every
vector in the tangent hyperplane as the velocity of a surface curve.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature FiniteGenus Submodule
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem flux_unit_normal {S : Set E3} {γ V : ℝ → E3} {t : ℝ} {g : E3 → ℝ}
    (hs : embedded_surface S) (hg : defines_surface_at 2 g S (γ t))
    (hu : MassUnitAt S γ V t) (hm : ∀ᶠ u in 𝓝 t, γ u ∈ S) :
    ⟪gapLocalNormal g (γ t),V t⟫ = 0 ∧ ∃ c : ℝ, HasDerivAt V (c • gapLocalNormal g (γ t)) t := by
  obtain ⟨hx,_,hd,a,ha,ho⟩ := hu
  obtain ⟨_,hn,_,hk⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have ht := flux_tangent hs (show MassTangent S (γ t) (V t) from ⟨γ,t,rfl,hd,hm⟩)
  rw [gap_tangentConeAt_eq hx hg hn (fun z => (hk z).mp),SetLike.mem_coe,
    mem_orthogonal_singleton_iff_inner_right] at ht
  refine ⟨ht,?_⟩
  obtain ⟨φ,_,he,hφ,hS,_,⟨i,hi,hi'⟩,_⟩ := normal_chart_of_equation hx hg hn hk
  have hacc : a ∈ (ℝ ∙ gapLocalNormal g (γ t))ᗮᗮ := by
    refine (mem_orthogonal' _ _).mpr fun w hw => ho w ?_
    obtain ⟨b,hb⟩ := (hi' w).mp (mem_orthogonal_singleton_iff_inner_right.mp hw)
    let L : ℝ → Plane := fun s => s • b
    have h0 : L 0 = 0 := zero_smul ℝ b
    have hL : HasDerivAt L b 0 := by
      simpa only [one_smul,L] using (hasDerivAt_id' (0 : ℝ)).smul_const b
    refine ⟨φ ∘ L,0,(congrArg φ h0).trans he,?_,?_⟩
    · rw [← hb,← hi b]
      exact (hφ.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL h0.symm
    · have hlim : Tendsto L (𝓝 0) (𝓝 0) := h0 ▸ hL.continuousAt.tendsto
      exact hlim.eventually hS
  rw [orthogonal_orthogonal] at hacc
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hacc
  exact ⟨c,hc.symm ▸ ha⟩

end RemovableSingularityLean.IntrinsicFlux
