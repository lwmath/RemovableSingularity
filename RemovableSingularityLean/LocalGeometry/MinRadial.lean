/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinGraph
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# First order comparison on a regular branch

§2. Subtract the linear functional on ambient space given by the
terminal unit velocity. Its restriction to the graph has the same
differential as the radial coordinate. The remaining error is little-o
even along a competitor with no pointwise differentiability assumption.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

omit [FiniteDimensional ℝ E] in
theorem IsMetricGraph.radial_bound (h : IsMetricGraph u U X S)
    {r : E → ℝ} {v : E} (hy : y ∈ U) (hv : graphMetric (fderiv ℝ u y) v v = 1)
    (hr : DifferentiableAt ℝ r y)
    (he : ∀ w, fderiv ℝ r y w = graphMetric (fderiv ℝ u y) v w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 y, r q - r y ≤ dist (X q) (X y) + ε * dist q y := by
  let a := fderiv ℝ X y v
  have ha : ‖a‖ = 1 := by
    have hu : ⟪a, a⟫ = 1 := (h.2.2.2.2.2 _ hy v v).trans hv
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith [norm_nonneg a]
  have hx := (h.2.2.1.contDiffAt (h.1.mem_nhds hy)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun q => r q - ⟪a, X q⟫) (0 : E →L[ℝ] ℝ) y := by
    have hf := hr.hasFDerivAt.sub ((innerSL ℝ a).hasFDerivAt.comp y hx.hasFDerivAt)
    have hzero : fderiv ℝ r y - (innerSL ℝ a).comp (fderiv ℝ X y) = 0 := by
      ext w
      exact sub_eq_zero.mpr ((he w).trans (h.2.2.2.2.2 _ hy v w).symm)
    rw [hzero] at hf
    exact hf
  filter_upwards [hd.isLittleO.bound hε] with q hq
  simp only [zero_apply, sub_zero, Real.norm_eq_abs] at hq
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm a (X q - X y))
  rw [ha, one_mul, inner_sub_right] at hi
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [hi, (le_abs_self _).trans hq]

omit [FiniteDimensional ℝ E] in
theorem IsMetricGraph.radial_along_path (h : IsMetricGraph u U X S)
    {r : E → ℝ} {v : E} {c : ℝ → E} {L t : ℝ}
    (ht : t ∈ Ico 0 L) (hy : c t ∈ U)
    (hc : LipschitzOnWith 1 c (Icc 0 L)) (hx : LipschitzOnWith 1 (X ∘ c) (Icc 0 L))
    (hv : graphMetric (fderiv ℝ u (c t)) v v = 1)
    (hr : DifferentiableAt ℝ r (c t))
    (he : ∀ w, fderiv ℝ r (c t) w = graphMetric (fderiv ℝ u (c t)) v w)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t, r (c s) ≤ r (c t) + (1 + ε) * (s - t) := by
  have ht' := Ico_subset_Icc_self ht
  have hct : Tendsto c (𝓝[>] t) (𝓝 (c t)) :=
    (hc.continuousOn t ht').tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht.2)
        (fun _ hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩)))
  filter_upwards [Ioo_mem_nhdsGT ht.2, hct.eventually (h.radial_bound hy hv hr he hε)]
    with s hs hq
  have hs' : s ∈ Icc 0 L := ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have ha := hc.dist_le_mul s hs' t ht'
  have hb := hx.dist_le_mul s hs' t ht'
  simp only [Function.comp_apply, NNReal.coe_one, one_mul, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hs.1)] at ha hb
  linarith only [hq, hb, mul_le_mul_of_nonneg_left ha hε.le]

end RemovableSingularityLean.LocalGeometry
