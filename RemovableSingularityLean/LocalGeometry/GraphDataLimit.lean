/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphFrameData
public import RemovableSingularityLean.LocalGeometry.GraphParallelLimit


/-!
# Uniform convergence of the moving frame data

§2. Pair the graph derivatives with the transported frames.
Continuity on a compact range now handles the curvature matrix and both
directions of the coordinate transformation, in operator norm.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

variable {ι : Type*} {l : Filter ι} {U K L : Set E} {u : E → ℝ} {f : ι → E → ℝ}
variable {X : Type*} {S : Set X} {T : ℝ} {a : ι → X → ℝ → E × E} {b : X → ℝ → E × E}
  {P : ι → X → ℝ → E →L[ℝ] E} {Q : X → ℝ → E →L[ℝ] E}

local notation "I" => Icc (-T) T

/-- No convergence of the frames, the curvature or the coordinate changes
is required as input. The limit frame has norm at most one by isometry. -/
theorem tendstoUniformlyOn_graphFrameData
    (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U) (hL : IsCompact L)
    (hu : ContDiffOn ℝ 2 u U)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) l K)
    (hT : 0 ≤ T)
    (ha : ∀ i, MapsTo (Function.uncurry (a i)) (S ×ˢ I) (K ×ˢ L))
    (hb : MapsTo (Function.uncurry b) (S ×ˢ I) (K ×ˢ L))
    (hz : TendstoUniformlyOn (fun i => Function.uncurry (a i)) (Function.uncurry b) l (S ×ˢ I))
    (hP : ∀ i, ∀ x ∈ S, IsGraphParallel (f i) (a i x) (P i x) T)
    (hQ : ∀ x ∈ S, IsGraphParallel u (b x) (Q x) T)
    (hv : ∀ x ∈ S, ∀ t ∈ I, HasDerivWithinAt (fun s => (b x s).1) (b x t).2 I t) :
    TendstoUniformlyOn (fun i q => graphCurvatureMatrix (f i) (a i q.1 q.2) (P i q.1 q.2))
      (fun q => graphCurvatureMatrix u (b q.1 q.2) (Q q.1 q.2)) l (S ×ˢ I) ∧
    TendstoUniformlyOn (fun i q => graphToFrame (f i) (a i q.1 q.2) (P i q.1 q.2))
      (fun q => graphToFrame u (b q.1 q.2) (Q q.1 q.2)) l (S ×ˢ I) ∧
    TendstoUniformlyOn (fun i q => graphFromFrame (f i) (a i q.1 q.2) (P i q.1 q.2))
      (fun q => graphFromFrame u (b q.1 q.2) (Q q.1 q.2)) l (S ×ˢ I) := by
  have hc := continuousOn_graphJet (L := L) ho hsub hu
  have hj := graph_uniform_along (hk.prod hL) hc (tendstoUniformlyOn_graphJet h1 h2) hz ha hb
  have hp := tendstoUniformlyOn_graphParallel ho hk hsub hL hu h1 h2 hT ha hb hz hP hQ
  have hd := ((hk.prod hL).image_of_continuousOn hc).prod
    (isCompact_closedBall (0 : E →L[ℝ] E) 1)
  have hm : MapsTo (fun q => (graphJet u (b q.1 q.2), Q q.1 q.2)) (S ×ˢ I)
      ((graphJet u '' (K ×ˢ L)) ×ˢ Metric.closedBall 0 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hm' : ∀ s ∈ I, (b x s).1 ∈ U :=
      fun s hs => hsub (hb (x := (x, s)) ⟨hx, hs⟩).1
    exact ⟨mem_image_of_mem _ (hb (x := (x, t)) ⟨hx, ht⟩), mem_closedBall_zero_iff.mpr
      (norm_graphFrame_le_one ((hQ x hx).isometry ho hu hm' (hv x hx) ht))⟩
  have h := graph_uniform_pair hj hp
  have hG := continuous_graphGamma_jet (E := E)
  have hA := graph_uniform_comp h hd hm continuous_graphCurvatureMatrix_jet
  have hIn := graph_uniform_comp h hd hm (continuous_graphFrameIn.comp
    (continuous_fst.fst.fst.prodMk (continuous_snd.prodMk (hG.comp continuous_fst))))
  have hOut := graph_uniform_comp h hd hm
    (continuous_graphFrameOut.comp (continuous_snd.prodMk (hG.comp continuous_fst)))
  exact ⟨hA, hIn, hOut⟩

end RemovableSingularityLean.LocalGeometry
