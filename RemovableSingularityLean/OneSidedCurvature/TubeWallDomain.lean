/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallPatch

/-!
# Continuation of the domain at fixed rank

§4. The local section preserves both strict inequalities
near the projected point. For a limit in the base disk, take a lift
in the compact closure of the admissible points. The rank is locally
constant at this lift, so only the radius or height can obstruct
continuation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The base points reached by rank k + 1 under both strict bounds. -/
@[expose] def tubeWallDomain (S : Set E3) (e : E3) (P : E3 → Plane) (h : E3 → ℝ)
    (d t H : ℝ) (D : Set Plane) (k : ℕ) : Set Plane :=
  {y ∈ D | ∃ x ∈ S, P x = y ∧ tubeRank S e P x = (k : ENat) + 1 ∧
    t < cappedRadius S d x ∧ h x < H}

theorem tube_wall_domain {S K : Set E3} {e : E3} {P : E3 → Plane} {h : E3 → ℝ}
    {d t H r C : ℝ} {D : Set Plane} (hs : embedded_surface S) (hh : ContinuousOn h S)
    (hp : Continuous P) (ho : IsOpen D) (hk : IsCompact K) (hks : K ⊆ S)
    (hcover : ∀ x ∈ S, P x ∈ D → h x ≤ H → x ∈ K) (hr : 0 < r)
    (hpatch : ∀ x ∈ S, P x ∈ D → t ≤ cappedRadius S d x → h x ≤ H →
      tubeWallPatch S e P h d r C x) (k : ℕ) :
    let A := tubeWallDomain S e P h d t H D k
    IsOpen A ∧ ∀ y ∈ closure A ∩ D, ∃ x ∈ S, P x = y ∧
      tubeRank S e P x = (k : ENat) + 1 ∧ t ≤ cappedRadius S d x ∧ h x ≤ H ∧
      (y ∈ frontier A → cappedRadius S d x = t ∨ h x = H) := by
  intro A
  have hc := mass_radius_continuous hs d
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨hy, x, hx, rfl, hkx, ht, hH⟩
    obtain ⟨_, _, u, hu, hm⟩ := hpatch x hx hy ht.le hH.le
    have hut : Tendsto u (𝓝 (P x)) (𝓝[S] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hu' := (hm _ (mem_ball_self hr)).2.2.2.1.continuousAt.tendsto
        rwa [hu] at hu'
      filter_upwards [ball_mem_nhds (P x) hr] with y hy'
      exact (hm y hy').1
    filter_upwards [ho.mem_nhds hy, ball_mem_nhds (P x) hr,
      hut.eventually ((hc x hx).eventually (lt_mem_nhds ht)),
      hut.eventually ((hh x hx).eventually (gt_mem_nhds hH))] with y hy' hb ht' hH'
    obtain ⟨hys, hpy, _, _, _, hky, _⟩ := hm y hb
    exact ⟨hy', u y, hys, hpy, hky.trans hkx, ht', hH'⟩
  let L := {x ∈ S | P x ∈ D ∧ tubeRank S e P x = (k : ENat) + 1 ∧
    t < cappedRadius S d x ∧ h x < H}
  have hsub : closure L ⊆ K := closure_minimal
    (fun x hx => hcover x hx.1 hx.2.1 hx.2.2.2.2.le) hk.isClosed
  have hcomp := hk.of_isClosed_subset isClosed_closure hsub
  have him : closure A ⊆ P '' closure L := by
    refine closure_minimal ?_ (hcomp.image hp).isClosed
    rintro _ ⟨hy, x, hx, rfl, hkx, ht, hH⟩
    exact ⟨x, subset_closure ⟨hx, hy, hkx, ht, hH⟩, rfl⟩
  refine ⟨hA, ?_⟩
  rintro y ⟨hy, hyD⟩
  obtain ⟨x, hx, rfl⟩ := him hy
  have hxs := hks (hsub hx)
  have hls : L ⊆ S := fun _ h => h.1
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : t ≤ cappedRadius S d x := ge_of_tendsto ((hc x hxs).mono hls)
    (eventually_mem_nhdsWithin.mono fun _ h => h.2.2.2.1.le)
  have hH : h x ≤ H := le_of_tendsto ((hh x hxs).mono hls)
    (eventually_mem_nhdsWithin.mono fun _ h => h.2.2.2.2.le)
  have hl := (hpatch x hxs hyD ht hH).2.1.filter_mono (nhdsWithin_mono x hls)
  obtain ⟨z, hz, he⟩ := (eventually_mem_nhdsWithin.and hl).exists
  have hrank := he.symm.trans hz.2.2.1
  refine ⟨x, hxs, rfl, hrank, ht, hH, ?_⟩
  intro hf
  rcases ht.eq_or_lt with he | ht'
  · exact Or.inl he.symm
  rcases hH.eq_or_lt with he | hH'
  · exact Or.inr he
  exact (hf.2 (hA.interior_eq.symm ▸ (show P x ∈ A from
    ⟨hyD, x, hxs, rfl, hrank, ht', hH'⟩))).elim

end RemovableSingularityLean.OneSidedCurvature
