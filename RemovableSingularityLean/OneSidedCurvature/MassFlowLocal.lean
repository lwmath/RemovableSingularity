/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowChart
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import RemovableSingularityLean.LocalGeometry.GraphLocalFlow
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Local uniqueness of unit geodesics and a uniform existence time

§2 and §4. Project both curves into any common
graph patch and use uniqueness of the C² graph spray. The graph flow on
a compact set of velocities supplies one time window near each point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

variable {S U K : Set E3} {x v : E3} {γ β V W : ℝ → E3} {t : ℝ}

theorem MassUnitAt.congr (h : MassUnitAt S γ V t)
    (he : β =ᶠ[𝓝 t] γ) (hv : W =ᶠ[𝓝 t] V) : MassUnitAt S β W t := by
  obtain ⟨hm, hn, hd, A, ha, ho⟩ := h
  refine ⟨he.self_of_nhds.symm ▸ hm, hv.self_of_nhds.symm ▸ hn, ?_, A,
    ha.congr_of_eventuallyEq hv, ?_⟩
  · rw [hv.self_of_nhds]
    exact hd.congr_of_eventuallyEq he
  · rwa [he.self_of_nhds]

theorem MassChart.unique (c : MassChart S) (hx : γ t ∈ c.X '' c.D)
    (h : ∀ᶠ s in 𝓝 t, MassUnitAt S γ V s) (h' : ∀ᶠ s in 𝓝 t, MassUnitAt S β W s)
    (he : γ t = β t) (hv : V t = W t) :
    γ =ᶠ[𝓝 t] β ∧ V =ᶠ[𝓝 t] W := by
  have lift (α Z : ℝ → E3) (ha : α t ∈ c.X '' c.D)
      (hg : ∀ᶠ s in 𝓝 t, MassUnitAt S α Z s) :
      let z := fun s => (c.coord (α s), c.P (Z s))
      ∀ᶠ s in 𝓝 t, HasDerivAt z (graphSpray c.u (z s)) s ∧
        (z s).1 ∈ c.D ∧ c.X (z s).1 = α s := by
    have ht := tendsto_nhdsWithin_iff.mpr
      ⟨hg.self_of_nhds.2.2.1.continuousAt, hg.mono fun _ hs => hs.1⟩
    filter_upwards [ht.eventually (c.near ha), eventually_eventually_nhds.mpr hg] with s hs hh
    exact ⟨c.to_graph hs hh, c.coord_mem hs⟩
  obtain ⟨r, hr, hm⟩ := Metric.mem_nhds_iff.mp
    ((lift γ V hx h).and (lift β W (he ▸ hx) h'))
  let z := fun s => (c.coord (γ s), c.P (V s))
  let w := fun s => (c.coord (β s), c.P (W s))
  have hzw := eqOn_graph_integralCurve (by simp) c.graph.1 c.graph.2.1 (convex_ball t r)
    (z := z) (w := w) (fun _ hs => (hm hs).1.1.hasDerivWithinAt)
    (fun _ hs => (hm hs).2.1.hasDerivWithinAt)
    (fun _ hs => (hm hs).1.2.1) (fun _ hs => (hm hs).2.2.1)
    (mem_ball_self hr) (by simp [z, w, he, hv])
  have heq : γ =ᶠ[𝓝 t] β := by
    filter_upwards [ball_mem_nhds t hr] with s hs
    exact (hm hs).1.2.2.symm.trans ((congrArg (fun p => c.X p.1) (hzw hs)).trans
      (hm hs).2.2.2)
  refine ⟨heq, ?_⟩
  filter_upwards [h, h', eventually_eventually_nhds.mpr heq] with s hs hs' hg
  exact hs.2.2.1.unique (hs'.2.2.1.congr_of_eventuallyEq hg)

local notation "Args" => (ℝ × E3 × E3)

/-- One C¹ map in time and ambient initial data gives all the unit
geodesics starting near the center with tangent initial velocity. -/
theorem MassChart.flow (c : MassChart S) (hx : x ∈ c.X '' c.D) :
    ∃ (R : ℝ) (Φ : Args → E3 × E3), 0 < R ∧
      ∀ᶠ y in 𝓝[S] x, ∀ v : E3, ‖v‖ = 1 → MassTangent S y v →
        Φ (0, y, v) = (y, v) ∧ ∀ s ∈ Ioo (-R) R,
          MassUnitAt S (fun r => (Φ (r, y, v)).1) (fun r => (Φ (r, y, v)).2) s ∧
          ContDiffAt ℝ 1 Φ (s, y, v) := by
  let L := closedBall (0 : Plane) 1
  have hk : IsCompact ({c.coord x} ×ˢ L) := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hm : MapsTo Prod.fst ({c.coord x} ×ˢ L) c.D :=
    fun p hp => (show p.1 = c.coord x from hp.1).symm ▸ (c.coord_mem hx).1
  obtain ⟨W, B, R, Ψ, hW, hsub, _, _, hB, hR, h0, hz, hstay, _, hreg, _⟩ :=
    exists_local_graph_flow (by simp) c.graph.1 c.graph.2.1 hk hm
  obtain ⟨A, D, hA, _, hxA, hLD, hAD⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hW hsub
  let Z := fun p : Args => Ψ p.1 (c.coord p.2.1, c.P p.2.2)
  let Φ := fun p : Args => (c.X (Z p).1, fderiv ℝ c.X (Z p).1 (Z p).2)
  have hcoord : ContDiff ℝ 1 c.coord := c.P.contDiff.sub contDiff_const
  have hX : ContDiffOn ℝ 2 c.X c.D :=
    contDiffOn_const.add (c.i.toContinuousLinearMap.contDiff.contDiffOn.add
      (c.graph.2.1.smul contDiffOn_const))
  refine ⟨R, Φ, hR, ?_⟩
  filter_upwards [c.near hx, hcoord.continuous.continuousWithinAt.eventually
    (hA.eventually_mem (singleton_subset_iff.mp hxA))] with y hy hyA
  intro v hv htan
  let p := (c.coord y, c.P v)
  have hp : p ∈ W := by
    apply hAD
    refine ⟨hyA, hLD (mem_closedBall_zero_iff.mpr ?_)⟩
    exact (c.P.le_opNorm v).trans (by rw [hv, mul_one]; exact c.bound)
  let z := fun r => Ψ r p
  let I := Icc (-R) R
  have hdom (s : ℝ) (hs : s ∈ I) : (z s).1 ∈ c.D := hB (hstay _ hp hs)
  have hi : z 0 = p := h0 _ hp
  have hzero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hR.le, hR.le⟩
  have hspeed := graphMetric_eq_initial_of_graphSpray c.graph.1 c.graph.2.1
    (z := z) (hz _ hp) hdom
  have hv0 : ‖c.lift z 0‖ = 1 := by
    rw [lift, hi]
    exact (congrArg norm (c.velocity hy htan)).trans hv
  constructor
  · change (c.X (z 0).1, fderiv ℝ c.X (z 0).1 (z 0).2) = _
    rw [hi]
    exact Prod.ext (c.coord_mem hy).2 (c.velocity hy htan)
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  constructor
  · refine c.of_graph (z := z) (hdom s hs')
      ((hz _ hp _ hs').hasDerivAt (Icc_mem_nhds hs.1 hs.2)) ?_
    have he := c.graph.2.2.2.2.2 _ (hdom 0 hzero) (z 0).2 (z 0).2
    rw [hspeed s hs', ← hspeed 0 hzero, ← he, real_inner_self_eq_norm_sq]
    exact (congrArg (· ^ 2) hv0).trans (one_pow _)
  · have hZ : ContDiffAt ℝ 1 Z (s, y, v) :=
      (hreg.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hs, hp⟩)).comp _
        (contDiffAt_fst.prodMk ((hcoord.contDiffAt.comp _ contDiffAt_snd.fst).prodMk
          (c.P.contDiff.contDiffAt.comp _ contDiffAt_snd.snd)))
    have hd := hX.contDiffAt (c.graph.1.mem_nhds (hdom s hs'))
    exact ((hd.of_le (m := 1) (by decide)).comp (s, y, v) hZ.fst).prodMk
      (((hd.fderiv_right (m := 1) (by decide)).comp (s, y, v) hZ.fst).clm_apply hZ.snd)

/-- The window is uniform over all unit initial directions, including at
points near the edge of the specified compact set. -/
theorem mass_flow_window (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact K) (hks : K ⊆ S) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ∃ Φ : Args → E3 × E3,
      ∀ᶠ y in 𝓝[S] x, ∀ v : E3, ‖v‖ = 1 → MassTangent S y v →
        Φ (0, y, v) = (y, v) ∧ ∀ s ∈ Ioo (-R) R,
          MassUnitAt S (fun r => (Φ (r, y, v)).1) (fun r => (Φ (r, y, v)).2) s ∧
          ContDiffAt ℝ 1 Φ (s, y, v) := by
  refine hk.induction_on ⟨1, one_pos, fun _ h => False.elim h⟩ ?_ ?_ ?_
  · rintro A B h ⟨R, hr, hw⟩
    exact ⟨R, hr, fun x hx => hw x (h hx)⟩
  · rintro A B ⟨R, hr, hw⟩ ⟨T, ht, hw'⟩
    refine ⟨min R T, lt_min hr ht, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨Φ, hΦ⟩ := hw _ hx
      refine ⟨Φ, hΦ.mono fun y hy v hv hv' => ?_⟩
      obtain ⟨h0, h1⟩ := hy _ hv hv'
      exact ⟨h0, fun s h => h1 s (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
        (min_le_left _ _) h)⟩
    · obtain ⟨Φ, hΦ⟩ := hw' _ hx
      refine ⟨Φ, hΦ.mono fun y hy v hv hv' => ?_⟩
      obtain ⟨h0, h1⟩ := hy _ hv hv'
      exact ⟨h0, fun s h => h1 s (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
        (min_le_right _ _) h)⟩
  · intro x hx
    obtain ⟨c, hc, _⟩ := MassChart.exists_at hs hp ho (hks hx)
    obtain ⟨R, Φ, hr, hΦ⟩ := c.flow hc
    exact ⟨_, nhdsWithin_mono _ hks (eventually_eventually_nhdsWithin.mpr hΦ),
      R, hr, fun _ h => ⟨Φ, h⟩⟩

end RemovableSingularityLean.OneSidedCurvature
