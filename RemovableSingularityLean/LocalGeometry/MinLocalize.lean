/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinBranch

/-!
# Localization of minimizing rays to one inverse branch

§2 of `p:flow`. Project the compact set of ray data outside a chosen
neighborhood onto the length and endpoint. Uniqueness at the center of the
neighborhood excludes the central pair from that projection. Continuity of
the distance then excludes all nearby minimizing pairs as well.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

/-- A property holding near every point of the central fiber of a compact
set holds throughout the fibers over nearby points of a continuous graph. -/
theorem eventually_forall_mem_compact_fiber
    {X T V : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace T] [T2Space T]
    [TopologicalSpace V] {A : Set (T × V × X)} {d : X → T} {y : X}
    {good : T × V × X → Prop} (ha : IsCompact A) (hd : ContinuousAt d y)
    (hg : ∀ v, (d y, v, y) ∈ A → ∀ᶠ p in 𝓝 (d y, v, y), good p) :
    ∀ᶠ q in 𝓝 y, ∀ v, (d q, v, q) ∈ A → good (d q, v, q) := by
  let f : T × V × X → T × X := fun p => (p.1, p.2.2)
  let B := A ∩ (interior {p | good p})ᶜ
  have hb : IsClosed (f '' B) :=
    ((ha.inter_right isOpen_interior.isClosed_compl).image
      (continuous_fst.prodMk continuous_snd.snd)).isClosed
  have hy : (d y, y) ∉ f '' B := by
    rintro ⟨⟨t, v, q⟩, ⟨hp, hn⟩, he⟩
    change (t, q) = (d y, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hn (mem_interior_iff_mem_nhds.mpr (hg v hp))
  have hc : ContinuousAt (fun q => (d q, q)) y := hd.prodMk_nhds continuousAt_id
  filter_upwards [hc (hb.isOpen_compl.mem_nhds hy)] with q hq v hv
  by_contra hn
  exact hq ⟨(d q, v, q), ⟨hv, fun h => hn (interior_subset h)⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d u : E → ℝ} {U K : Set E} {x y : E} {R : ℝ}

/-- Once all central minimizing rays have the same initial velocity, the
local inverse at any one of them captures every nearby minimizing ray. -/
theorem eventually_minimizing_rays_of_branch
    (hd : ContinuousAt d y) (hy : 0 < d y) (hyr : d y < R)
    (ha : IsCompact (graphRayEnds u K x R))
    (hu : ∀ z w, IsUnitGraphRay u K x y (d y) z → IsUnitGraphRay u K x y (d y) w →
      (z 0).2 = (w 0).2)
    {z : ℝ → E × E} (hz : IsUnitGraphRay u K x y (d y) z)
    {r : E → ℝ} {v : E → E}
    (hb : ∀ᶠ p in 𝓝 (d y, (z 0).2, y), p ∈ graphRayEnds u K x R →
      r p.2.2 = p.1 ∧ v p.2.2 = p.2.1) :
    ∀ᶠ q in 𝓝 y, ∀ c, IsUnitGraphRay u K x q (d q) c →
      r q = d q ∧ (c 0).2 = v q := by
  have hg := eventually_forall_mem_compact_fiber ha hd
    (good := fun p => p ∈ graphRayEnds u K x R → r p.2.2 = p.1 ∧ v p.2.2 = p.2.1) (by
      rintro b ⟨_, w, hx, hw, hq, hc, hk, hs⟩
      have he : b = (z 0).2 := hw.symm.trans (hu w z ⟨hx, hq, hc, hk, hs⟩ hz)
      rw [he]
      exact hb)
  filter_upwards [hg, hd (Ioo_mem_nhds hy hyr)] with q hq ht c hc
  have hm : (d q, (c 0).2, q) ∈ graphRayEnds u K x R :=
    ⟨⟨ht.1.le, ht.2.le⟩, c, hc.1, rfl, hc.2⟩
  have he := hq _ hm hm
  exact ⟨he.1, he.2.symm⟩

/-- A unique initial velocity at one endpoint yields a single regular
minimizing branch on a neighborhood of that endpoint. -/
theorem exists_local_minimizing_branch
    (hd : ContinuousAt d y) (hy : 0 < d y) (hyr : d y < R)
    (ha : IsCompact (graphRayEnds u K x R)) (hreg : HasRegularGraphRays u U K x R)
    (hex : ∀ᶠ q in 𝓝 y, ∃ z, IsUnitGraphRay u K x q (d q) z)
    (hu : ∀ z w, IsUnitGraphRay u K x y (d y) z → IsUnitGraphRay u K x y (d y) w →
      (z 0).2 = (w 0).2) :
    ∃ (r : E → ℝ) (v : E → E), ContDiffAt ℝ 2 r y ∧ ContDiffAt ℝ 1 v y ∧
      ∀ᶠ q in 𝓝 y, r q = d q ∧ (∃ z, IsUnitGraphRay u K x q (d q) z) ∧
        ∀ z, IsUnitGraphRay u K x q (d q) z → (z 0).2 = v q := by
  obtain ⟨z, hz⟩ := hex.self_of_nhds
  obtain ⟨r, v, _, hr, hv, _, _, hb⟩ := hreg hy hyr hz
  refine ⟨r, v, hr, hv, ?_⟩
  filter_upwards [hex, eventually_minimizing_rays_of_branch hd hy hyr ha hu hz hb] with q hq he
  obtain ⟨c, hc⟩ := hq
  exact ⟨(he c hc).1, ⟨c, hc⟩, fun w hw => (he w hw).2⟩

end RemovableSingularityLean.LocalGeometry
