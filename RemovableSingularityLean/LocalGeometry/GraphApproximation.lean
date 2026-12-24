/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBasis
public import RemovableSingularityLean.LocalGeometry.GraphShape
public import RemovableSingularityLean.LocalGeometry.GraphMollification
public import RemovableSingularityLean.LocalGeometry.GraphUniform
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Metric and curvature of smooth approximating graphs

§2. The derivative of the induced metric and the determinant
of the shape endomorphism depend continuously on the slope and Hessian.
Consequently the same smooth heights approximate all three geometric fields
on a compact set. For surfaces the determinant is the Gauss curvature.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U K : Set E} {u : E → ℝ}

theorem contDiffOn_graphMetricForm_fderiv (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (fun x => graphMetricForm (fderiv ℝ u x)) U :=
  (contDiff_graphMetricForm.of_le (by simp)).comp_contDiffOn (hu.fderiv_of_isOpen ho le_rfl)

theorem contDiff_graphMetricForm_fderiv (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => graphMetricForm (fderiv ℝ u x)) :=
  contDiff_graphMetricForm.comp (hu.fderiv_right (by simp))

theorem fderiv_graphMetricForm_fderiv {x : E} (hu : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (fun y => graphMetricForm (fderiv ℝ u y)) x =
      (fderiv ℝ graphMetricForm (fderiv ℝ u x)).comp (fderiv ℝ (fderiv ℝ u) x) :=
  fderiv_fun_comp x (contDiff_graphMetricForm.differentiable (by simp) _)
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

/-- Reuse the standard operator norm instance to shorten typeclass search for
the uniformity on derivatives of bilinear forms. Consumers restating the full
metric derivative limit can use `attribute [local instance] graphBilinearNormedGroup`. -/
noncomputable local instance graphBilinearNormedGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

variable [FiniteDimensional ℝ E]

theorem continuousOn_graphGauss_fderiv (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun x => graphGauss (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x)) U := by
  have hp : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen ho le_rfl
  exact continuous_graphGauss.comp_continuousOn
    (hp.continuousOn.prodMk (hp.continuousOn_fderiv_of_isOpen ho le_rfl))

/-- Uniform slope and Hessian convergence on a compact set give C¹ convergence
of the metric and uniform convergence of the determinant of the shape endomorphism. -/
theorem graph_geometry_convergence {ι : Type*} {l : Filter ι} {f : ι → E → ℝ}
    (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) U)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) l K) :
    TendstoUniformlyOn (fun i x => graphMetricForm (fderiv ℝ (f i) x))
      (fun x => graphMetricForm (fderiv ℝ u x)) l K ∧
    TendstoUniformlyOn (fun i => fderiv ℝ (fun x => graphMetricForm (fderiv ℝ (f i) x)))
      (fderiv ℝ (fun x => graphMetricForm (fderiv ℝ u x))) l K ∧
    TendstoUniformlyOn (fun i x => graphGauss (fderiv ℝ (f i) x) (fderiv ℝ (fderiv ℝ (f i)) x))
      (fun x => graphGauss (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x)) l K := by
  have hp : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen ho le_rfl
  have hc := (hp.continuousOn.prodMk (hp.continuousOn_fderiv_of_isOpen ho le_rfl)).mono hsub
  have hpH := graph_uniform_pair h1 h2
  refine ⟨graph_uniform_compact h1 hk (hp.continuousOn.mono hsub)
    contDiff_graphMetricForm.continuous, ?_,
    graph_uniform_compact (g := fun q => graphGauss q.1 q.2) hpH hk hc continuous_graphGauss⟩
  have hd : Continuous (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) =>
      (fderiv ℝ graphMetricForm q.1).comp q.2) :=
    ((contDiff_graphMetricForm.continuous_fderiv (by simp)).comp continuous_fst).clm_comp
      continuous_snd
  refine ((graph_uniform_compact hpH hk hc hd).congr_right ?_).congr ?_
  · intro x hx
    exact (fderiv_graphMetricForm_fderiv (hu.contDiffAt (ho.mem_nhds (hsub hx)))).symm
  · exact Eventually.of_forall fun i x hx =>
      (fderiv_graphMetricForm_fderiv ((hf i).contDiffAt (ho.mem_nhds (hsub hx)))).symm

/-- A single sequence of smooth heights simultaneously approximates the C² graph,
its C¹ metric, and its continuous curvature on the chosen compact set. -/
theorem exists_graph_geometry_approximation (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) :
    ∃ f : ℕ → E → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ TendstoUniformlyOn f u atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) atTop K ∧
      TendstoUniformlyOn (fun i x => graphMetricForm (fderiv ℝ (f i) x))
        (fun x => graphMetricForm (fderiv ℝ u x)) atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (fun x => graphMetricForm (fderiv ℝ (f i) x)))
        (fderiv ℝ (fun x => graphMetricForm (fderiv ℝ u x))) atTop K ∧
      TendstoUniformlyOn (fun i x => graphGauss (fderiv ℝ (f i) x) (fderiv ℝ (fderiv ℝ (f i)) x))
        (fun x => graphGauss (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ u) x)) atTop K := by
  obtain ⟨f, hf, h0, h1, h2⟩ := exists_graph_smooth_approximation ho hk hsub hu
  exact ⟨f, hf, h0, h1, h2, graph_geometry_convergence ho hk hsub hu
    (fun i => ((hf i).of_le (by simp)).contDiffOn) h1 h2⟩

end RemovableSingularityLean.LocalGeometry
