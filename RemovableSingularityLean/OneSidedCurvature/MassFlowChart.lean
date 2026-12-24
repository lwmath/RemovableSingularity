/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinGraph
public import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.LocalGeometry.MinTerminal
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Changing charts on a unit geodesic

§2 and §4. Use the ambient velocity and normal
acceleration to recognize the same geodesic in different C² graph charts.
The charts must be relatively open in the entire surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

variable {S U : Set E3} {x v : E3} {γ V : ℝ → E3} {t : ℝ}

/-- Tangent velocities, expressed by local surface curves. -/
@[expose] def MassTangent (S : Set E3) (x v : E3) : Prop :=
  ∃ (β : ℝ → E3) (s : ℝ), β s = x ∧ HasDerivAt β v s ∧ ∀ᶠ r in 𝓝 s, β r ∈ S

/-- An ambient unit geodesic at a time in its domain. -/
@[expose] def MassUnitAt (S : Set E3) (γ V : ℝ → E3) (t : ℝ) : Prop :=
  γ t ∈ S ∧ ‖V t‖ = 1 ∧ HasDerivAt γ (V t) t ∧
    ∃ a : E3, HasDerivAt V a t ∧ ∀ w, MassTangent S (γ t) w → ⟪a, w⟫ = 0

/-- Graph data with an ambient linear projection. -/
structure MassChart (S : Set E3) where
  o : E3
  n : E3
  i : Plane →ₗᵢ[ℝ] E3
  u : Plane → ℝ
  D : Set Plane
  P : E3 →L[ℝ] Plane
  unit : ‖n‖ = 1
  ortho : ∀ a, ⟪n, i a⟫ = 0
  bound : ‖P‖ ≤ 1
  graph : IsMetricGraph u D (tangentGraph o i n u) S
  left : ∀ a ∈ D, P (tangentGraph o i n u a) - P o = a
  patch : ∀ a ∈ D, tangentGraph o i n u '' D ∈ 𝓝[S] (tangentGraph o i n u a)

namespace MassChart

variable (c : MassChart S) {a b : Plane}

@[expose] noncomputable def X := tangentGraph c.o c.i c.n c.u

@[expose] noncomputable def coord (x : E3) := c.P x - c.P c.o

@[expose] noncomputable def lift (z : ℝ → Phase) (s : ℝ) :=
  fderiv ℝ c.X (z s).1 (z s).2

theorem exists_at (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hx : x ∈ S) :
    ∃ c : MassChart S, x ∈ c.X '' c.D ∧ c.o = x ∧ fderiv ℝ c.u 0 = 0 := by
  obtain ⟨r, hr, hru⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hp.1 hx))
  let L := min r 1
  have hl : 0 < L := lt_min hr one_pos
  have hk := hp.isCompact_inter (isCompact_closedBall x r) hru
  obtain ⟨w, _, hmax⟩ := hk.exists_isMaxOn ⟨x, hx, mem_closedBall_self hr.le⟩
    ((RemovalCriteria.continuousOn_gapBaseCurvature hs).mono inter_subset_left)
  have hc := mul_nonneg hl.le (RemovalCriteria.gapBaseCurvature_nonneg S w)
  have hsub (y) (hy : y ∈ S) (hd : intrinsicEDist S x y < ENNReal.ofReal L) :
      y ∈ S ∩ closedBall x r := by
    refine ⟨hy, ?_⟩
    rw [mem_closedBall, dist_comm, ← ENNReal.ofReal_le_ofReal_iff hr.le, ← edist_dist]
    exact (edist_le_intrinsicEDist S x y).trans
      (hd.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  obtain ⟨i, u, hn, hi, h0, hd, hu, _, _, P, hP, _, hg, _⟩ :=
    exists_uniform_tangent_disk hs hx hk inter_subset_left hl (min_le_right _ _) hc hsub
      (fun y hy h => mul_le_mul_of_nonneg_left (hmax (hsub y hy h)) hl.le)
  refine ⟨⟨x, _, i, u, _, P, hn, hi, hP,
    isMetricGraph_of_frame isOpen_ball hu hn hi (o := x) (fun a ha => (hg a ha).1),
    fun a ha => (hg a ha).2.1, fun a ha => (hg a ha).2.2.2.1⟩, ?_, rfl, hd⟩
  exact ⟨0, mem_ball_self (mul_pos (tangentFraction_pos hc) hl),
    by simp [X, tangentGraph, h0]⟩

theorem coord_mem (hx : x ∈ c.X '' c.D) : c.coord x ∈ c.D ∧ c.X (c.coord x) = x := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [show c.coord (c.X a) = a from c.left _ ha]
  exact ⟨ha, rfl⟩

theorem near (hx : x ∈ c.X '' c.D) : c.X '' c.D ∈ 𝓝[S] x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact c.patch _ ha

theorem diff (ha : a ∈ c.D) : DifferentiableAt ℝ c.X a :=
  (c.graph.2.2.1.contDiffAt (c.graph.1.mem_nhds ha)).differentiableAt one_ne_zero

theorem tangent (ha : a ∈ c.D) (b : Plane) :
    MassTangent S (c.X a) (fderiv ℝ c.X a b) := by
  let β (s : ℝ) := a + s • b
  have he : β 0 = a := by simp [β]
  have hb : HasDerivAt β b 0 := by
    simpa only [one_smul, β] using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  refine ⟨c.X ∘ β, 0, congrArg c.X he,
    (c.diff ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 hb he.symm, ?_⟩
  exact (hb.continuousAt.eventually (c.graph.1.eventually_mem (he.symm ▸ ha))).mono
    fun _ h => c.graph.2.2.2.1 h

theorem velocity (hx : x ∈ c.X '' c.D) (hv : MassTangent S x v) :
    fderiv ℝ c.X (c.coord x) (c.P v) = v := by
  obtain ⟨β, s, rfl, hd, hm⟩ := hv
  have h : HasDerivAt (c.coord ∘ β) (c.P v) s :=
    (c.P.hasFDerivAt.comp_hasDerivAt s hd).sub_const _
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt, hm⟩
  apply HasDerivAt.unique _ hd
  refine ((c.diff (c.coord_mem hx).1).hasFDerivAt.comp_hasDerivAt s h).congr_of_eventuallyEq ?_
  exact (ht.eventually (c.near hx)).mono fun _ h => (c.coord_mem h).2.symm

theorem lift_deriv {v : Plane} {z : ℝ → Phase} (ha : (z t).1 ∈ c.D)
    (hz : HasDerivAt z (v, b) t) :
    ∃ A, HasDerivAt (c.lift z) A t ∧ ∀ w,
      ⟪A, fderiv ℝ c.X (z t).1 w⟫ =
        graphMetric (fderiv ℝ c.u (z t).1) (b + graphGamma c.u ((z t).1,v) (z t).2) w := by
  let p := fun s => fderiv ℝ c.u (z s).1
  let q := fderiv ℝ (fderiv ℝ c.u) (z t).1 v
  have hc := c.graph.2.1.contDiffAt (c.graph.1.mem_nhds ha)
  have hp : HasDerivAt p q t :=
    ((hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt t hz.fst
  have hv := (c.i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz.snd).add
    ((hp.clm_apply hz.snd).smul_const c.n)
  refine ⟨c.i b + (q (z t).2 + p t b) • c.n, hv.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hz.continuousAt.fst.eventually (c.graph.1.eventually_mem ha)] with s hs
    exact fderiv_tangentGraph_apply c.o c.i c.n
      ((c.graph.2.1.contDiffAt (c.graph.1.mem_nhds hs)).differentiableAt (by decide)) _
  intro w
  rw [X, fderiv_tangentGraph_apply c.o c.i c.n (hc.differentiableAt (by decide)),
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, c.unit, one_pow, c.ortho, real_inner_comm c.n (c.i b), c.ortho,
    c.i.inner_map_map, graphGamma, graphConnection_projection]
  dsimp only [p, q]
  ring

theorem of_graph {z : ℝ → Phase} (ha : (z t).1 ∈ c.D)
    (hz : HasDerivAt z (graphSpray c.u (z t)) t)
    (hv : graphMetric (fderiv ℝ c.u (z t).1) (z t).2 (z t).2 = 1) :
    MassUnitAt S (fun s => c.X (z s).1) (c.lift z) t := by
  have hd : HasDerivAt (fun s => (z s).1) (z t).2 t :=
    (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t hz
  obtain ⟨A, hA, he⟩ := c.lift_deriv (v := (z t).2) ha (b := -graphGamma c.u (z t) (z t).2) hz
  refine ⟨c.graph.2.2.2.1 ha, ?_, (c.diff ha).hasFDerivAt.comp_hasDerivAt t hd, A, hA, ?_⟩
  · have hh := (c.graph.2.2.2.2.2 _ ha (z t).2 (z t).2).trans hv
    rw [real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans (one_pow _).symm)
  intro w hw
  have hv := c.velocity (mem_image_of_mem c.X ha) hw
  rw [show c.coord (c.X (z t).1) = (z t).1 from c.left _ ha] at hv
  rw [← hv, he, neg_add_cancel, graphMetric, inner_zero_left, map_zero, zero_mul, zero_add]

/-- At every time in the overlap, the actual projection of an ambient
geodesic is a solution of this chart's spray. -/
theorem to_graph (hx : γ t ∈ c.X '' c.D)
    (h : ∀ᶠ s in 𝓝 t, MassUnitAt S γ V s) :
    let z := fun s => (c.coord (γ s), c.P (V s))
    HasDerivAt z (graphSpray c.u (z t)) t := by
  intro z
  obtain ⟨_, _, hd, A, hA, ho⟩ := h.self_of_nhds
  have ha : (z t).1 ∈ c.D := (c.coord_mem hx).1
  have hz : HasDerivAt z ((z t).2, c.P A) t :=
    ((c.P.hasFDerivAt.comp_hasDerivAt t hd).sub_const _).prodMk
      (c.P.hasFDerivAt.comp_hasDerivAt t hA)
  obtain ⟨B, hB, he⟩ := c.lift_deriv ha hz
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt, h.mono fun _ hs => hs.1⟩
  have hBA : B = A := by
    refine HasDerivAt.unique hB (hA.congr_of_eventuallyEq ?_)
    filter_upwards [ht.eventually (c.near hx), eventually_eventually_nhds.mpr h] with s hs hh
    exact c.velocity hs ⟨γ, s, rfl, hh.self_of_nhds.2.2.1, hh.mono fun _ h => h.1⟩
  refine hz.congr_deriv (Prod.ext rfl (eq_neg_of_add_eq_zero_left ?_))
  apply graphMetric_left_ext (p := fderiv ℝ c.u (z t).1)
  intro w
  have hw := c.tangent ha w
  rw [show c.X (z t).1 = γ t from (c.coord_mem hx).2] at hw
  rw [← he, hBA, ho _ hw, graphMetric, inner_zero_left, map_zero, zero_mul, zero_add]

end MassChart

end RemovableSingularityLean.OneSidedCurvature
