/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAtoms
import RemovableSingularityLean.LocalGeometry.TSTransitionBase
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# A chart normal through the chosen central normal

§6. Fix a regular defining equation
at the base point. The pointwise normals at nearby centers
agree with its normal up to sign.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p n : X → E3} {z : X} {S : Set E3} {T : ℝ}

theorem band_chart_normal (hs : embedded_surface S) (hp : ContDiffAt ℝ 1 p z)
    (hmem : ∀ᶠ w in 𝓝 z, p w ∈ S) :
    ∃ n : X → E3, n z = gapBaseNormal S (p z) (p z) ∧ ContDiffAt ℝ 1 n z ∧
      ∀ᶠ w in 𝓝 z, gapBaseNormal S (p w) (p w) = n w ∨
        gapBaseNormal S (p w) (p w) = -n w := by
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hmem.self_of_nhds
  have hh := gap_local_normal_eventually hf
  refine ⟨fun w => gapLocalNormal f (p w),by rw [he],hh.self_of_nhds.1.comp z hp,?_⟩
  filter_upwards [hmem,hp.continuousAt.eventually hh] with w hw hw'
  obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs hw
  rw [hg',ts_flip_normal hw hg hw'.2.2.1]
  split <;> simp

theorem band_center_transverse {x : E3} (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ f, defines_surface_at 2 f S x ∧ fderiv ℝ f x (gapBaseNormal S x x) ≠ 0 := by
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hx
  obtain ⟨_,hn,_,hv⟩ := (gap_local_normal_eventually hf).self_of_nhds
  refine ⟨f,hf,?_⟩
  rw [he,Ne,hv,real_inner_self_eq_norm_sq,hn,one_pow]
  exact one_ne_zero

end RemovableSingularityLean.Weights
