/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowCurvature
public import RemovableSingularityLean.LocalGeometry.GraphConnection
public import RemovableSingularityLean.LocalGeometry.GraphCoordinates
public import RemovableSingularityLean.LocalGeometry.GraphShape
import RemovableSingularityLean.LocalGeometry.GraphUniform
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Common bounds for graph flows and parallel coordinates

§2. Uniform approximation places the slopes and Hessians in a common
compact set, including the finite initial part of the approximating sequence.
On its product with the compact velocity set and the closed unit ball of frames,
the spray, connection, changes of coordinates and surface Jacobi operator
have a common norm bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped ContDiff

private theorem compact_graph_approximation_range {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y] {K : Set X} {g : X → Y} {f : ℕ → X → Y}
    (hk : IsCompact K) (hg : ContinuousOn g K) (hf : ∀ i, ContinuousOn (f i) K)
    (ht : TendstoUniformlyOn f g atTop K) :
    ∃ S : Set Y, IsCompact S ∧ MapsTo g K S ∧ ∀ i, MapsTo (f i) K S := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos)
  refine ⟨cthickening 1 (g '' K) ∪ accumulate (fun i => f i '' K) N,
    (hk.image_of_continuousOn hg).cthickening.union
      (isCompact_accumulate (fun i => hk.image_of_continuousOn (hf i)) N), ?_, ?_⟩
  · exact fun x hx => Or.inl (self_subset_cthickening _ (mem_image_of_mem g hx))
  · intro i x hx
    rcases le_total N i with hi | hi
    · exact Or.inl (mem_cthickening_of_dist_le _ (g x) _ _ (mem_image_of_mem g hx)
        ((dist_comm _ _).trans_le (hN i hi x hx).le))
    · exact Or.inr (mem_accumulate.mpr ⟨i, hi, mem_image_of_mem (f i) hx⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U K L : Set E} {u : E → ℝ} {f : ℕ → E → ℝ}

/-- Uniform coefficient bounds on a compact position and velocity range. A frame
orthonormal in the graph metric satisfies the required Euclidean norm bound. -/
@[expose] def GraphBounds (C : ℝ) (K L : Set E) (u : E → ℝ) : Prop :=
  ∀ z ∈ K ×ˢ L, ∀ P : E →L[ℝ] E, ‖P‖ ≤ 1 →
    let p := fderiv ℝ u z.1
    let H := fderiv ℝ (fderiv ℝ u) z.1
    let G := graphGamma u z
    ‖graphSpray u z‖ ≤ C ∧ ‖G‖ ≤ C ∧ ‖graphFrameIn p P G‖ ≤ C ∧
      ‖graphFrameOut P G‖ ≤ C ∧
      ‖surfaceJacobiOperator (graphGauss p H) (graphFrameInv p P z.2)‖ ≤ C

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)
local notation "Data" => (Dual × Hess) × E × (E →L[ℝ] E)

private theorem compact_graph_data_bound (K : Set E) {S : Set (Dual × Hess)}
    (hs : IsCompact S) (hL : IsCompact L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : E → ℝ,
      MapsTo (fun x => (fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x)) K S → GraphBounds C K L g := by
  let G := fun a : Data => graphConnection a.1.1 (a.1.2 a.2.1)
  have hg : Continuous G := contDiff_graphConnection.continuous.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.clm_apply continuous_snd.fst))
  let B := fun a : Data =>
    max ‖(a.2.1, -(G a) a.2.1)‖ (max ‖G a‖ (max ‖graphFrameIn a.1.1 a.2.2 (G a)‖
      (max ‖graphFrameOut a.2.2 (G a)‖
        ‖surfaceJacobiOperator (graphGauss a.1.1 a.1.2) (graphFrameInv a.1.1 a.2.2 a.2.1)‖)))
  have hb : Continuous B := by
    let : NormedAddCommGroup (E × E) := inferInstance
    let : NormedSpace ℝ (E × E) := inferInstance
    have hi : Continuous (fun a : Data => graphFrameIn a.1.1 a.2.2 (G a)) :=
      continuous_graphFrameIn.comp
        (continuous_fst.fst.prodMk (continuous_snd.snd.prodMk hg))
    have hout : Continuous (fun a : Data => graphFrameOut a.2.2 (G a)) :=
      continuous_graphFrameOut.comp (continuous_snd.snd.prodMk hg)
    have hv : Continuous (fun a : Data => graphFrameInv a.1.1 a.2.2 a.2.1) :=
      (continuous_graphFrameInv.comp (continuous_fst.fst.prodMk
        continuous_snd.snd)).clm_apply continuous_snd.fst
    have hj := continuous_surfaceJacobiOperator.comp
      ((continuous_graphGauss.comp continuous_fst).prodMk hv)
    exact (continuous_snd.fst.prodMk (hg.clm_apply continuous_snd.fst).neg).norm.max
      (hg.norm.max (hi.norm.max (hout.norm.max hj.norm)))
  obtain ⟨C, hC⟩ := (hs.prod (hL.prod (isCompact_closedBall (0 : E →L[ℝ] E) 1))).bddAbove_image
    hb.continuousOn
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro g h z hz P hP
  have hm : B ((fderiv ℝ g z.1, fderiv ℝ (fderiv ℝ g) z.1), z.2, P) ≤ max 1 C :=
    (hC (mem_image_of_mem B ⟨h hz.1, hz.2, mem_closedBall_zero_iff.mpr hP⟩)).trans
      (le_max_right _ _)
  simp only [B, max_le_iff] at hm
  exact hm

/-- One bound works for the limit graph and every smooth approximant, for all
velocities in the given compact set and all frames of operator norm at most one. -/
theorem graph_uniform_bounds (ho : IsOpen U) (hk : IsCompact K) (hsub : K ⊆ U)
    (hL : IsCompact L) (hu : ContDiffOn ℝ 2 u U) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) atTop K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u))
      atTop K) :
    ∃ C : ℝ, 1 ≤ C ∧ GraphBounds C K L u ∧ ∀ i, GraphBounds C K L (f i) := by
  have : ProperSpace Hess := FiniteDimensional.proper ℝ Hess
  have hp : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen ho le_rfl
  have hc := (hp.continuousOn.prodMk (hp.continuousOn_fderiv_of_isOpen ho le_rfl)).mono hsub
  have hci (i : ℕ) : ContinuousOn
      (fun x => (fderiv ℝ (f i) x, fderiv ℝ (fderiv ℝ (f i)) x)) K := by
    have hpi : ContDiff ℝ 1 (fderiv ℝ (f i)) := (hf i).fderiv_right (by simp)
    exact (hpi.continuous.prodMk (hpi.continuous_fderiv one_ne_zero)).continuousOn
  obtain ⟨S, hs, h, hi⟩ := compact_graph_approximation_range hk hc hci (graph_uniform_pair h1 h2)
  obtain ⟨C, hc₁, hb⟩ := compact_graph_data_bound K hs hL
  exact ⟨C, hc₁, hb u h, fun i => hb (f i) (hi i)⟩

end RemovableSingularityLean.LocalGeometry
