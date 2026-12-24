/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteUniform
public import RemovableSingularityLean.RemovalCriteria.WhiteNormalCompact
public import RemovableSingularityLean.RemovalCriteria.WhiteSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifting every radial segment on a fixed disk

§2 and §3. The speed estimates keep a partial lift away from
both the edge of the curvature window and the boundary of the tilt
condition. Compactness supplies a continuation step on this surface.
The radius of the disk of directions depends only on the window size.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3} {c : ℝ} {a : Plane}
local notation "Q" => i.toContinuousLinearMap.adjoint
local notation "W" => (S ⊓ closedBall (0 : E3) c : Set E3)
local notation "U" => whiteLiftRegion S n c

private theorem white_compact_core (hs : embedded_surface S)
    (hc : 0 < c) (hw : IsCompact W) (n : E3) :
    ∃ K : Set E3, IsCompact K ∧ K ⊆ whiteLiftRegion S n c ∧
      ∀ x ∈ S, ‖x‖ ≤ c / 2 → ∀ f : E3 → ℝ, defines_surface_at 2 f S x →
        ‖n - gapLocalNormal f x‖ ≤ 1 / 4 → x ∈ K := by
  let L := {z : E3 × E3 | z.1 ∈ W ∧ ∃ f : E3 → ℝ,
      defines_surface_at 2 f S z.1 ∧ z.2 = gapLocalNormal f z.1}
  have hl : IsCompact L := white_compact_normals hs hw inter_subset_left
  let E := {z : E3 × E3 | ‖z.1‖ ≤ c / 2 ∧ ‖n - z.2‖ ≤ 1 / 4}
  have he : IsClosed E := (isClosed_le continuous_fst.norm continuous_const).inter
    (isClosed_le (continuous_const.sub continuous_snd).norm continuous_const)
  refine ⟨Prod.fst '' (L ∩ E), (hl.inter_right he).image continuous_fst, ?_, ?_⟩
  · rintro _ ⟨z, ⟨⟨hz, f, hf, heq⟩, h₁, h₂⟩, rfl⟩
    refine ⟨hz.1, h₁.trans_lt (half_lt_self hc), f, hf, ?_⟩
    rw [← heq]
    exact h₂.trans_lt (by norm_num)
  · intro x hx hx' f hf htilt
    have hball : x ∈ closedBall (0 : E3) c :=
      mem_closedBall_zero_iff.mpr (hx'.trans (half_lt_self hc).le)
    exact ⟨(x, gapLocalNormal f x), ⟨⟨⟨hx, hball⟩, f, hf, rfl⟩, hx', htilt⟩, rfl⟩

private theorem white_endpoint (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hbase : ∃ f : E3 → ℝ, defines_surface_at 2 f S 0 ∧ n = gapLocalNormal f 0)
    (hk : ∀ x ∈ W, gapBaseCurvature S x ≤ 2)
    (ha : ‖a‖ < min (c / 4) (1 / 16)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {γ : ℝ → E3} (h0 : γ 0 = 0) (hγ : ContinuousOn γ (Icc 0 t))
    (hpath : ∀ s ∈ Icc 0 t, γ s ∈ U ∧ Q (γ s) = s • a) :
    ‖γ t‖ ≤ c / 2 ∧ ∃ f : E3 → ℝ, defines_surface_at 2 f S (γ t) ∧
      ‖n - gapLocalNormal f (γ t)‖ ≤ 1 / 4 := by
  have hh (s) (h : s ∈ Icc 0 t) :
      ∃ f : E3 → ℝ, defines_surface_at 2 f S (γ s) ∧
        ‖n - gapLocalNormal f (γ s)‖ < 1 / 2 ∧ (s = 0 → gapLocalNormal f (γ s) = n) := by
    by_cases hz : s = 0
    · obtain ⟨f, hf, he⟩ := hbase
      rw [hz, h0]
      exact ⟨f, hf, by rw [← he, sub_self, norm_zero]; norm_num, fun _ => he.symm⟩
    obtain ⟨f, hf, he⟩ := (hpath s h).1.2.2
    exact ⟨f, hf, he, fun h => (hz h).elim⟩
  choose! f hf htilt hinit using hh
  let N := fun s => gapLocalNormal (f s) (γ s)
  have hcurv (s) (h : s ∈ Icc 0 t) : gapBaseCurvature S (γ s) ≤ 2 :=
    hk _ ⟨(hpath s h).1.1, mem_closedBall_zero_iff.mpr (hpath s h).1.2.1.le⟩
  have hzero : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.1
  have hend : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1
  obtain ⟨hp, hv⟩ := white_radial_lift_control (N := N) (a := a) hs hn hi
    (convex_Icc 0 t) hγ (fun s h => ⟨(hpath s h).1.1, (hpath s h).2⟩)
    (fun s h => ⟨f s, hf s h, rfl⟩) htilt hcurv 0 hzero t hend
  have ht' : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg ht.1]; exact ht.2
  have hp' := hp.trans (mul_le_of_le_one_right (by positivity) ht')
  have hv' := hv.trans (mul_le_of_le_one_right (by positivity) ht')
  rw [h0, sub_zero] at hp'
  rw [show N 0 = n from hinit 0 hzero rfl, norm_sub_rev] at hv'
  exact ⟨hp'.trans (by linarith [(lt_min_iff.mp ha).1]), f t, hf t hend,
    hv'.trans (by linarith [(lt_min_iff.mp ha).2])⟩

/-- The same disk of directions works on every normalized surface
with the given curvature window, even with arbitrarily many sheets. -/
theorem white_radial_lift (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) (h0 : (0 : E3) ∈ S)
    (hbase : ∃ f : E3 → ℝ, defines_surface_at 2 f S 0 ∧ n = gapLocalNormal f 0)
    (hc : 0 < c) (hw : IsCompact W) (hk : ∀ x ∈ W, gapBaseCurvature S x ≤ 2)
    (ha : ‖a‖ < min (c / 4) (1 / 16)) :
    ∃ γ : ℝ → E3, γ 0 = 0 ∧ ContinuousOn γ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U ∧ Q (γ s) = s • a := by
  obtain ⟨K, hK, hsub, hcore⟩ := white_compact_core hs hc hw n
  obtain ⟨r, hr, hsect⟩ := white_uniform_sections hn hi hK hsub
  have hstart : (0 : E3) ∈ U := by
    obtain ⟨f, hf, he⟩ := hbase
    exact ⟨h0, by rwa [norm_zero], f, hf, by rw [← he, sub_self, norm_zero]; norm_num⟩
  apply white_segment (P := fun s x => x ∈ U ∧ Q x = s • a) hr
    ⟨hstart, by rw [map_zero, zero_smul]⟩
  intro t ht γ hz hγ hpath
  obtain ⟨hsize, f, hf, htilt⟩ := white_endpoint hs hn hi hbase hk ha ht hz hγ hpath
  have hx := (hpath t (right_mem_Icc.mpr ht.1)).1.1
  obtain ⟨φ, hφ, hsec⟩ := hsect _ (hcore _ hx hsize f hf htilt)
  rw [(hpath t (right_mem_Icc.mpr ht.1)).2] at hφ hsec
  have hball (s) (h : s ∈ Icc t (t + r)) : s • a ∈ ball (t • a) r := by
    rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h.1)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show s - t ≤ r by linarith [h.2])
      (norm_nonneg a)) ?_
    exact mul_lt_of_lt_one_right hr (by linarith [(lt_min_iff.mp ha).2])
  refine ⟨fun s => φ (s • a), hφ, ?_, fun s h => (hsec _ (hball s h)).2⟩
  exact fun s h => ((hsec _ (hball s h)).1.continuousAt.comp
    (f := fun t : ℝ => t • a) (continuous_id.smul continuous_const).continuousAt).continuousWithinAt

end RemovableSingularityLean.RemovalCriteria
