/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand

/-!
# An orthonormal chart centered at a point

§2. Postcompose a smooth chart with an affine change of coordinates
so its inverse sends the coordinate frame at zero to an orthonormal frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

private theorem exists_chart_frame {e : OpenPartialHomeomorph N E3} {y : E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hy : y ∈ e.target) :
    ∃ B : E3 ≃L[ℝ] E3, ∀ u v : E3,
      inner ℝ (chartLift e y (B u)) (chartLift e y (B v)) = inner ℝ u v := by
  have hb := chartLift_bijective (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hy
  let L : E3 ≃L[ℝ] TangentSpace I₃ (e.symm y) :=
    ContinuousLinearEquiv.ofBijective (chartLift e y)
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  let U : E3 ≃ₗᵢ[ℝ] TangentSpace I₃ (e.symm y) :=
    (stdOrthonormalBasis ℝ E3).equiv (stdOrthonormalBasis ℝ _)
      (finCongr L.toLinearEquiv.finrank_eq)
  refine ⟨U.toContinuousLinearEquiv.trans L.symm, fun u v => ?_⟩
  change inner ℝ (L (L.symm (U u))) (L (L.symm (U v))) = _
  rw [L.apply_symm_apply, L.apply_symm_apply, U.inner_map_map]

omit [IsManifold I₃ ∞ N] in
private theorem chart_affine_inner {e : OpenPartialHomeomorph N E3} {y : E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hy : y ∈ e.target)
    (B : E3 ≃L[ℝ] E3) (u v : E3) :
    let c := e.transHomeomorph ((Homeomorph.subRight y).trans B.symm.toHomeomorph)
    inner ℝ (chartLift c 0 u) (chartLift c 0 v) =
      inner ℝ (chartLift e y (B u)) (chartLift e y (B v)) := by
  intro c
  let a := fun x => B x + y
  have ha : a 0 = y := by simp only [a, map_zero, zero_add]
  have hda : HasFDerivAt a (B : E3 →L[ℝ] E3) 0 := B.hasFDerivAt.add_const y
  have hde : MDifferentiableAt I₃ I₃ e.symm (a 0) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (ha.symm ▸ hy)).mdifferentiableAt (by simp)
  have heq (w : E3) : chartLift c 0 w = chartLift e (a 0) (B w) := by
    refine (mfderiv_comp_apply _ hde hda.differentiableAt.mdifferentiableAt w).trans ?_
    rw [mfderiv_eq_fderiv, hda.fderiv]
    rfl
  rw [heq u, heq v]
  exact congrArg (fun z => inner ℝ (chartLift e z (B u)) (chartLift e z (B v))) ha

/-- Every point has a smooth chart centered there, with metric equal to
the identity at the origin. -/
theorem exists_centered_chart (p : N) :
    ∃ e : OpenPartialHomeomorph N E3, e ∈ IsManifold.maximalAtlas I₃ ∞ N ∧
      p ∈ e.source ∧ e p = 0 ∧ chartMetric e 0 = ContinuousLinearMap.id ℝ E3 := by
  let e := chartAt E3 p
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E3 p
  obtain ⟨B, hB⟩ := exists_chart_frame he (e.map_source hp)
  let a := (Homeomorph.subRight (e p)).trans B.symm.toHomeomorph
  let c := e.transHomeomorph a
  refine ⟨c, ?_, hp, ?_, ?_⟩
  · have ha : ContDiff ℝ ∞ a :=
      B.symm.contDiff.comp (contDiff_id.sub (contDiff_const (c := e p)))
    have ha' : ContDiff ℝ ∞ a.symm := B.contDiff.add (contDiff_const (c := e p))
    apply c.mem_maximalAtlas_of_contMDiffOn
    · exact ha.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp ha'.contMDiff.contMDiffOn
        (fun _ hx => hx)
  · change B.symm (e p - e p) = 0
    rw [sub_self, map_zero]
  · apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [inner_chartMetric]
    exact (chart_affine_inner he (e.map_source hp) B u v).trans (hB u v)

end RemovableSingularityLean.LocalGeometry
