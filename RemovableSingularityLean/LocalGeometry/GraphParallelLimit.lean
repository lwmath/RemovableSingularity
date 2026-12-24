/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphSprayLimit
public import RemovableSingularityLean.LocalGeometry.GraphParallel
public import RemovableSingularityLean.LocalGeometry.GraphTransportLimit


/-!
# Stability of the actual graph frames

§2. Given uniform convergence of the lifted trajectories, derive
the convergence of the connection and the frames. Neither the slope nor the
frame at time zero is fixed across the approximating graphs.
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

/-- The parallel frames converge uniformly in the initial parameter and time. -/
theorem tendstoUniformlyOn_graphParallel
    (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U) (hL : IsCompact L)
    (hu : ContDiffOn ℝ 2 u U)
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) l K)
    (hT : 0 ≤ T)
    (ha : ∀ i, MapsTo (Function.uncurry (a i)) (S ×ˢ I) (K ×ˢ L))
    (hb : MapsTo (Function.uncurry b) (S ×ˢ I) (K ×ˢ L))
    (hz : TendstoUniformlyOn (fun i => Function.uncurry (a i)) (Function.uncurry b) l (S ×ˢ I))
    (hP : ∀ i, ∀ x ∈ S, IsGraphParallel (f i) (a i x) (P i x) T)
    (hQ : ∀ x ∈ S, IsGraphParallel u (b x) (Q x) T) :
    TendstoUniformlyOn (fun i => Function.uncurry (P i)) (Function.uncurry Q) l (S ×ˢ I) := by
  let D := (graphJet u) '' (K ×ˢ L)
  have hc := continuousOn_graphJet (L := L) ho hsub hu
  have hd : IsCompact D := (hk.prod hL).image_of_continuousOn hc
  have hm : MapsTo (fun q => graphJet u (b q.1 q.2)) (S ×ˢ I) D :=
    (mapsTo_image _ _).comp hb
  have hj := graph_uniform_along (hk.prod hL) hc (tendstoUniformlyOn_graphJet h1 h2) hz ha hb
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hT, hT⟩
  have hinit := graph_uniform_comp hj hd hm
    (continuous_graphBasis.comp continuous_fst.fst)
  have hi : TendstoUniformlyOn (fun i x => P i x 0) (fun x => Q x 0) l S := by
    have h := (hinit.comp (fun x => (x, (0 : ℝ)))).mono
      (show S ⊆ _ from fun _ hx => ⟨hx, h0⟩)
    exact (h.congr_right (fun x hx => (hQ x hx).1.symm)).congr
      (Eventually.of_forall fun i x hx => (hP i x hx).1.symm)
  obtain ⟨C, hC⟩ := hd.exists_bound_of_continuousOn continuous_graphGamma_jet.continuousOn
  have hγ := graph_uniform_comp hj hd hm continuous_graphGamma_jet.neg
  refine tendstoUniformlyOn_graph_transport (S := S) (l := l) (T := T)
    (A := fun i x t => -graphGamma (f i) (a i x t))
    (B := fun x t => -graphGamma u (b x t)) (P := P) (Q := Q)
    (le_max_left 0 C) zero_le_one ?_ (fun i x hx => (hP i x hx).2)
    (fun x hx => (hQ x hx).2) ?_ hi hγ
  · intro x hx t ht
    rw [norm_neg]
    exact (hC _ (hm (x := (x, t)) ⟨hx, ht⟩)).trans (le_max_right _ _)
  · intro x hx
    rw [(hQ x hx).1]
    exact norm_graphFrame_le_one (graphMetric_graphBasis _)

end RemovableSingularityLean.LocalGeometry
