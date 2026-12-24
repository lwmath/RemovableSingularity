/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVBundle
public import RemovableSingularityLean.LocalGeometry.ChartConnectionField
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth

/-!
# Coordinates on the unit normal bundle

§2. Pair with the coordinate frame to read off the normal
covector. Its metric dual is the original unit vector.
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

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Coordinate covector of a geometric unit normal. -/
@[expose] noncomputable def avCoord (e : OpenPartialHomeomorph N E3) (p : AVUnit N) : E3 :=
  ∑ i, ⟪chartField e (fun _ => b₃ i) p.val.1,p.val.2⟫ • b₃ i

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
theorem av_coord_apply
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y : E3} (hy : y ∈ e.target) (n : TangentSpace I₃ (e.symm y)) (hn : ‖n‖ = 1) :
    chartNormal e y (avCoord e ⟨⟨e.symm y,n⟩,hn⟩) = n := by
  obtain ⟨z,rfl⟩ := (chartNormal_bijective he hs hy).2 n
  apply congrArg (chartNormal e y)
  change ∑ i, ⟪chartField e (fun _ => b₃ i) (e.symm y),chartNormal e y z⟫ • b₃ i = z
  simp_rw [chartField_apply he hs hy,real_inner_comm (chartNormal e y z),
    inner_chartNormal_chartLift he hs hy,real_inner_comm _ z]
  exact (b₃).sum_repr' z

theorem av_coord_continuous
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (p : AVUnit N) (hp : p.val.1 ∈ e.source) : ContinuousAt (avCoord e) p := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  unfold avCoord ContinuousAt
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Tendsto.smul ?_ tendsto_const_nhds
  have hw := mdifferentiableAt_chartField he hs (e.map_source hp)
    (differentiableAt_const (𝕜 := ℝ) (b₃ i))
  rw [e.left_inv hp] at hw
  have hi : MDifferentiableAt (I₃).tangent (I₃).tangent
      (id : TangentBundle I₃ N → TangentBundle I₃ N) p.val := mdifferentiableAt_id
  have hp' : MDifferentiableAt (I₃).tangent I₃
      (fun q : TangentBundle I₃ N => q.1) p.val :=
    Bundle.mdifferentiableAt_proj (fun x : N => TangentSpace I₃ x)
  exact (MDifferentiableAt.inner_bundle (b := fun q : TangentBundle I₃ N => q.1)
    (v := fun q => chartField e (fun _ => b₃ i) q.1) (w := fun q => q.2)
    (hw.comp p.val hp') hi).continuousAt.comp continuousAt_subtype_val

end RemovableSingularityLean.LocalGeometry
