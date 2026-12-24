/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.EulerEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Choosing cuts that are regular on the surface and its outer boundary

§3. Use the actual differentials on the two tangent spaces.
At a boundary extremum, independence of the three differentials would
give both higher and lower values on the same boundary. A single cut
avoids the critical values of both restrictions.
-/

public section

open Set Metric Topology Filter

namespace RemovableSingularityLean.FiniteGenus

/-- Critical points of a height restricted to the punctured surface. -/
@[expose] def surface_critical (S : Set E3) (p : E3) (R : ℝ) (u : E3 → ℝ) : Set E3 :=
  {x ∈ S ∩ closedBall p R | ∃ f : E3 → ℝ, defines_surface_at 2 f S x ∧
    ∀ v, fderiv ℝ f x v = 0 → fderiv ℝ u x v = 0}

/-- Critical points of the restriction to Γ. This is a set of points of
the compactified window to match the count of boundary components. -/
@[expose] def rim_critical (S : Set E3) (p : E3) (R : ℝ) (u : E3 → ℝ) :
    Set (insert p (S ∩ closedBall p R) : Set E3) :=
  {x ∈ outer_rim S p R | ∃ f : E3 → ℝ, defines_surface_at 2 f S x.val ∧
    ∀ v, fderiv ℝ f x.val v = 0 → fderiv ℝ (fun y => dist y p) x.val v = 0 →
      fderiv ℝ u x.val v = 0}

variable {S : Set E3} {p : E3} {u : E3 → ℝ} {R ρ t : ℝ}

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "U" => (u ∘ (Subtype.val : K → E3))
local notation "Γ" => outer_rim S p R
local notation "B" => rim_critical S p R u
local notation "Z" => surface_critical S p R u

/-- A common regular value avoids both critical sets. -/
theorem regular_height_of_avoidance (ha : t ∉ u '' Z) (hb : t ∉ U '' B) :
    regular_height S p R u t := by
  intro x hx ht f hf
  by_cases hr : dist x p = R
  · let z : K := ⟨x, .inr hx⟩
    by_contra h
    refine hb ⟨z, ⟨hr, f, hf, ?_⟩, ht⟩
    intro v hv hw
    exact Classical.byContradiction fun hn => h ⟨v, hv, hn, fun _ => hw⟩
  · by_contra h
    refine ha ⟨x, ⟨hx, f, hf, ?_⟩, ht⟩
    intro v hv
    exact Classical.byContradiction fun hn => h ⟨v, hv, hn, fun he => (hr he).elim⟩

/-- A cofinal regular choice with finite truncated critical set and
with no boundary critical value at the selected level. -/
theorem exists_regular_height_cut
    (hp : proper_in S (ball p ρ \ {p})) (hρ : R < ρ)
    (hu : ContinuousOn u (closedBall p R)) (h0 : u p = 0)
    (hlocal : ∀ x ∈ W, ∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite)
    (hb : (B).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ regular_height S p R u t ∧ t ∉ U '' B ∧
      IsCompact (superlevel S p R u t) ∧ {x ∈ Z | t ≤ u x}.Finite := by
  have ha : closure S ∩ (closedBall p R \ {p}) ⊆ S :=
    fun _ h => hp.2 ⟨h.1, closedBall_subset_ball hρ h.2.1, h.2.2⟩
  obtain ⟨r, hr, h, havoid, hc, hf⟩ := exists_regular_positive_cut
    («Z» := Z) (isCompact_closedBall _ _) ha hu h0 (fun _ hx => hx.1) hlocal
    (hb.image Subtype.val) hε
  have hn : r ∉ U '' B := by
    rintro ⟨x, hx, rfl⟩
    exact havoid ⟨_, .inr ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨r, hr, h, regular_height_of_avoidance ?_ hn, hn, hc, hf⟩
  rintro ⟨x, hx, rfl⟩
  exact havoid ⟨x, .inl hx, rfl⟩

/-- If the height differential is nonzero along the rim, every property
of all nearby boundary values holds on a full interval of real values. -/
private theorem rim_value_neighborhood {x : K} (hx : x ∈ Γ)
    {f : E3 → ℝ} (hf : defines_surface_at 2 f S x.val)
    (hu : ContDiffAt ℝ 1 u x.val) (hr : 0 < R)
    (hm : Function.Surjective ((fderiv ℝ f x.val).prod
      ((fderiv ℝ (fun y => dist y p) x.val).prod (fderiv ℝ u x.val))))
    {P : ℝ → Prop} (hP : ∀ᶠ z in 𝓝[Γ] x, P (U z)) :
    ∀ᶠ a in 𝓝 (U x), P a := by
  have he : dist x.val p = R := hx
  have hn : x.val ≠ p := dist_pos.mp (he.symm ▸ hr)
  have hs : x.val ∈ S := (x.property.resolve_left hn).1
  have hz : f x.val = 0 := hf.2.2.self_of_nhds.mp hs
  have hc : ContDiffAt ℝ 1 (fun y => dist y p) x.val :=
    contDiffAt_id.dist ℝ contDiffAt_const hn
  have hd := hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hd' := hu.hasStrictFDerivAt (hu.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hmap := ((strict_surface_equation hf).1.prodMk (hd.prodMk hd')).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hm)
  rw [eventually_nhdsWithin_iff, IsInducing.subtypeVal.nhds_eq_comap, eventually_comap] at hP
  have hh : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (f x.val, dist x.val p, u x.val),
      w.1 = f x.val → w.2.1 = dist x.val p → P w.2.2 := by
    rw [← hmap, eventually_map]
    filter_upwards [hP, hf.2.2] with y hy hy'
    intro h₁ h₂
    have hg : dist y p = R := Eq.trans h₂ he
    have hys : y ∈ S := hy'.mpr (Eq.trans h₁ hz)
    exact hy ⟨y, .inr ⟨hys, mem_closedBall.mpr hg.le⟩⟩ rfl hg
  have ht : Tendsto (fun r : ℝ => (f x.val, dist x.val p, r)) (𝓝 (u x.val))
      (𝓝 (f x.val, dist x.val p, u x.val)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (ht.eventually hh).mono fun _ h => h rfl rfl

/-- Both kinds of boundary extrema lie in the same critical set. -/
theorem rim_extreme_critical (hs : embedded_surface S) (hr : 0 < R)
    (ho : regular_radius S p R) (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (x : K) (hx : x ∈ Γ) (hext : IsLocalMaxOn U Γ x ∨ IsLocalMinOn U Γ x) : x ∈ B := by
  have he : dist x.val p = R := hx
  have hn : x.val ≠ p := dist_pos.mp (he.symm ▸ hr)
  have hw : x.val ∈ W := x.property.resolve_left hn
  obtain ⟨f, hf⟩ := hs _ hw.1
  obtain ⟨w, hw₁, hw₂⟩ := ho _ hw.1 he f hf
  have hpair := transverse_coordinates (strict_surface_equation hf).2 hw₁ hw₂
  refine ⟨hx, f, hf, ?_⟩
  intro v hv₁ hv₂
  by_contra hv
  have hm := transverse_corner_coordinates hpair hv₁ hv₂ hv
  rcases hext with h | h
  · have hh := rim_value_neighborhood hx hf (hu _ hw) hr hm (P := fun a => a ≤ U x) h
    exact (frequently_gt_nhds (U x)) (hh.mono fun _ hy => not_lt_of_ge hy)
  · have hh := rim_value_neighborhood hx hf (hu _ hw) hr hm (P := fun a => U x ≤ a) h
    exact (frequently_lt_nhds (U x)) (hh.mono fun _ hy => not_lt_of_ge hy)

end RemovableSingularityLean.FiniteGenus
