/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVBundle
public import RemovableSingularityLean.LocalGeometry.AVTensor
public import RemovableSingularityLean.LocalGeometry.ChartConnectionField

/-!
# Intrinsic differential of the flow generator

§2. The connection is torsion-free. In the coordinate
formula for the derivative of the generator, the two lower
Christoffel indices may thus be interchanged.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}

open CovariantDerivative

/-- Spatial covariant derivative of the ambient velocity. -/
@[expose] noncomputable def avGradient (X : (x : N) → TangentSpace I₃ x) (x : N) :
    TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x :=
  letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  leviCivitaConnection I₃ N X x

private theorem av_christoffel
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y : E3} (hy : y ∈ e.target) (u v : E3) :
    chartConnection e y u v = chartConnection e y v u := by
  have h (u v w : E3) : ⟪fderiv ℝ (chartMetric e) y u v,w⟫ =
      ⟪fderiv ℝ (chartMetric e) y u w,v⟫ := by
    have a := mvfderiv_inner_chartField he hs hy (differentiableAt_const v) u w
    have b := mvfderiv_inner_chartField he hs hy (differentiableAt_const w) u v
    simp at a b
    rw [← a,← b]
    congr 2
    exact funext fun _ => real_inner_comm _ _
  apply (chartLift_bijective he hs hy).1
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z,rfl⟩ := (chartLift_bijective he hs hy).2 w
  rw [inner_chartConnection he hs hy,inner_chartConnection he hs hy]
  rw [h u v z,h v z u,h z u v,add_comm]

theorem av_gradient_chart
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    {y : E3} (hy : y ∈ e.target) {Y : E3 → E3} (hY : DifferentiableAt ℝ Y y)
    (h : ∀ᶠ z in 𝓝 y, X (e.symm z) = chartLift e z (Y z)) (v : E3) :
    avGradient X (e.symm y) (chartLift e y v) =
      chartLift e y (fderiv ℝ Y y v + chartConnection e y (Y y) v) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  have heq : ∀ᶠ x in 𝓝 (e.symm y), X x = chartField e Y x := by
    have he' := e.continuousAt (e.map_target hy)
    rw [ContinuousAt,e.right_inv hy] at he'
    filter_upwards [e.open_source.eventually_mem (e.map_target hy),he'.eventually h] with x hx h'
    rw [← chartField_apply he hs (e.map_source hx),e.left_inv hx] at h'
    exact h'
  have hc := (leviCivitaConnection I₃ N).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hX.mdifferentiable (by simp) (e.symm y)) (mdifferentiableAt_chartField he hs hy hY)
    univ_mem heq
  unfold avGradient
  rw [hc,leviCivita_chartField he hs hy hY,av_christoffel he hs hy]

/-- First variation density, using the trace contraction of the anisotropic tensor. -/
@[expose] noncomputable def avRate (G : (x : N) → TangentSpace I₃ x → ℝ)
    (X : (x : N) → TangentSpace I₃ x) (x : N) (n : TangentSpace I₃ x) : ℝ :=
  horizontal 0 (fun y v _ => G y v) x n (fun _ => X x) +
    (LinearMap.trace ℝ _ (avGradient X x).toLinearMap * G x n -
      fderiv ℝ (G x) n ((avGradient X x).adjoint n))

/-- The tensor contraction in any orthonormal frame. -/
theorem av_rate_frame (x : N) (n : TangentSpace I₃ x)
    (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I₃ x)) :
    avRate G X x n = horizontal 0 (fun y v _ => G y v) x n (fun _ => X x) +
      ∑ i, ∑ j, (G x n * ⟪b i,b j⟫ - ⟪b i,n⟫ * fderiv ℝ (G x) n (b j)) *
        ⟪b i,avGradient X x (b j)⟫ := by
  rw [av_tensor]
  rfl

end RemovableSingularityLean.LocalGeometry
