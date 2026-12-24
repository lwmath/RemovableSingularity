/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinSingle
public import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
public import RemovableSingularityLean.LocalGeometry.GraphSegmentFlow

/-!
# Extension past a differentiability point

§2. Continue a minimizing geodesic in the chart. The continuing
ray remains on its original regular branch, which by compactness also
contains the nearby minimizing rays. Thus it continues to minimize.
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

local notation "d" => chartDistance S (X x) X

theorem IsUnitGraphRay.extend {z : ℝ → E × E}
    (hz : IsUnitGraphRay u U x y T z) (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (ht : 0 < T) :
    ∃ (L : ℝ) (w : ℝ → E × E), T < L ∧ EqOn w z (Icc 0 T) ∧
      IsUnitGraphRay u U x (w L).1 L w := by
  have he : uIcc 0 T = Icc 0 T := uIcc_of_le ht.le
  obtain ⟨A, _, _, _, n, Ψ, _, _, hA, hs, _, hx, _, _, _, _, _, _, heq, hc, hU, _⟩ :=
    exists_graph_segment_flow (T := T) (z := z) hd ho hu (he.symm ▸ hz.2.2.1)
      (fun t h => hz.2.2.2.1 t (he ▸ h))
  rw [he] at hs heq
  obtain ⟨l, r, htr, hlr⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds (hs (right_mem_Icc.mpr ht.le)))
  obtain ⟨L, hL, hLr⟩ := exists_between htr.2
  have hsub : Icc 0 L ⊆ A := by
    intro s h
    rcases le_or_gt s T with hst | hst
    · exact hs ⟨h.1, hst⟩
    · exact hlr ⟨htr.1.trans hst, h.2.trans_lt hLr⟩
  let w := fun s : ℝ => (Ψ (s / n))^[n] (z 0)
  have heq' : EqOn w z (Icc 0 T) := fun _ h => heq _ h
  have h0 := heq' (left_mem_Icc.mpr ht.le)
  have hsol : IsIntegralCurveOn w (fun _ => graphSpray u) (Icc 0 L) := (hc _ hx).mono hsub
  have hm (s : ℝ) (hs : s ∈ Icc 0 L) : (w s).1 ∈ U := hU _ (hsub hs) _ hx
  refine ⟨L, w, hL, heq', (congrArg Prod.fst h0).trans hz.1, rfl, hsol, hm, ?_⟩
  intro t ht'
  rw [graphMetric_eq_initial_of_graphSpray ho hu hsol hm t ht', h0]
  exact hz.2.2.2.2 0 (left_mem_Icc.mpr ht.le)

/-- Extension in the same direction with the longer segment still
realizing the surface distance. -/
@[expose] def ExtendsMinimizing (u : E → ℝ) (U : Set E) (X : E → Space)
    (S : Set Space) (x : E) (T : ℝ) (z : ℝ → E × E) : Prop :=
  ∃ (L : ℝ) (w : ℝ → E × E), T < L ∧ EqOn w z (Icc 0 T) ∧
    IsUnitGraphRay u U x (w L).1 L w ∧
    intrinsicEDist S (X x) (X (w L).1) = ENNReal.ofReal L

theorem IsMetricGraph.extendsMinimizing (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (hr : HasRegularGraphRays u U K x R)
    (hy : y ∈ U) (hne : y ≠ x)
    (ht : intrinsicEDist S (X x) (X y) < ENNReal.ofReal R)
    (hdiff : DifferentiableAt ℝ (chartDistance S (X x) X) y)
    {z : ℝ → E × E} (hz : IsUnitGraphRay u U x y (d y) z) :
    ExtendsMinimizing u U X S x (d y) z := by
  obtain ⟨hp, hl, _⟩ := h.distance_pos_lt hx hy hne ht
  have hz' := h.ray_in_compact hKU hi ⟨hp.le, hl.le⟩ hz
  obtain ⟨r, v, _, _, _, _, _, hb⟩ := hr hp hl hz'
  have ha := isCompact_graphRayEnds h.1 h.2.1 hk hKU (hp.trans hl) x
  have hmin := eventually_minimizing_rays_of_branch hdiff.continuousAt hp hl ha
    (fun _ _ hz₁ hz₂ => congrArg Prod.snd
      (h.eqOn_minimizing_rays hd hKU hr hp hl hdiff hz₁ hz₂ (left_mem_Icc.mpr hp.le))) hz' hb
  obtain ⟨L, w, hL, he, hw⟩ := hz.extend hd h.1 h.2.1 hp
  have hy' : (w (d y)).1 = y :=
    (congrArg Prod.fst (he (right_mem_Icc.mpr hp.le))).trans hz.2.1
  have hc : ContinuousAt (fun s => (w s).1) (d y) :=
    (hw.2.2.1.continuousOn.continuousAt (Icc_mem_nhds hp hL)).fst
  have hf : Tendsto (fun s => (w s).1) (𝓝[>] (d y)) (𝓝 y) :=
    by simpa only [hy'] using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (d y))))
  have htend : Tendsto (fun s => (s, (z 0).2, (w s).1))
      (𝓝[>] (d y)) (𝓝 (d y, (z 0).2, y)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_const_nhds.prodMk_nhds hf)
  have hn := h.nearby_minimizers hd hx hk hKU hi hr hy hne ht
  obtain ⟨s, hs, hs', hm, hb', hq⟩ := (Eventually.and (Ioo_mem_nhdsGT hL)
    (Eventually.and (Ioo_mem_nhdsGT hl) ((hf.eventually hmin).and
      ((htend.eventually hb).and (hf.eventually hn))))).exists
  have hsub : Icc 0 s ⊆ Icc 0 L := Icc_subset_Icc_right hs.2.le
  have hspos := hp.trans hs.1
  have hw' : IsUnitGraphRay u U x (w s).1 s w :=
    ⟨hw.1, rfl, hw.2.2.1.mono hsub, fun t h' => hw.2.2.2.1 t (hsub h'),
      fun t h' => hw.2.2.2.2 t (hsub h')⟩
  have hmem := h.mem_rayEnds hKU hi ⟨hspos.le, hs'.2.le⟩ hw'.1 hw'.2.2.1
    hw'.2.2.2.1 hw'.2.2.2.2
  rw [he (left_mem_Icc.mpr hp.le)] at hmem
  obtain ⟨_, _, _, hdist, c, hc'⟩ := hq
  have hds : d (w s).1 = s := (hm c hc').1.symm.trans (hb' hmem).1
  exact ⟨s, w, hs.1, he, hw', hdist.trans (congrArg ENNReal.ofReal hds)⟩

end RemovableSingularityLean.LocalGeometry
