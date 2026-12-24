/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.AnnularCharts
public import RemovableSingularityLean.FiniteGenus.Exhaustion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compact regular superlevels and their cut genera

§3. Regularity of the level on the ambient surface and
on its outer circle gives half-space charts even at the corners. The
sum is bounded by the original finite-genus assumption on the same
punctured window.
-/

public section

open Set Metric Topology Filter

namespace RemovableSingularityLean.FiniteGenus

/-- Add a third independent functional using a vector tangent to the
joint level of the first two. -/
theorem transverse_corner_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L M P : E →L[ℝ] ℝ} (h : Function.Surjective (L.prod M))
    {v : E} (hv : L v = 0) (hw : M v = 0) (hp : P v ≠ 0) :
    Function.Surjective (L.prod (M.prod P)) := by
  rintro ⟨a, b, c⟩
  obtain ⟨u, hu⟩ := h (a, b)
  have hl : L u = a := congrArg Prod.fst hu
  have hm : M u = b := congrArg Prod.snd hu
  refine ⟨u + ((c - P u) / P v) • v, ?_⟩
  change (L _, M _, P _) = (a, b, c)
  rw [map_add, hl, map_smul, hv, smul_zero, add_zero, map_add, hm, map_smul, hw,
    smul_zero, add_zero, map_add, map_smul P _ v, smul_eq_mul, div_mul_cancel₀ _ hp, add_sub_cancel]

variable {S : Set E3} {p : E3} {R ρ t : ℝ} {u : E3 → ℝ}

/-- The compact cut in the original Euclidean chart. -/
@[expose] def superlevel (S : Set E3) (p : E3) (R : ℝ) (u : E3 → ℝ) (t : ℝ) : Set E3 :=
  {x ∈ S ∩ closedBall p R | t ≤ u x}

/-- Regularity of a height value on the surface and on its outer
boundary. At a corner take the direction tangent to both surfaces. -/
@[expose] def regular_height (S : Set E3) (p : E3) (R : ℝ) (u : E3 → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ S ∩ closedBall p R, u x = t → ∀ f : E3 → ℝ, defines_surface_at 2 f S x →
    ∃ v, fderiv ℝ f x v = 0 ∧ fderiv ℝ u x v ≠ 0 ∧
      (dist x p = R → fderiv ℝ (fun y => dist y p) x v = 0)

/-- Independence of the ambient defining equation and the active
constraints, for use on both the superlevel and its boundary. -/
theorem superlevel_transversality (hs : embedded_surface S) (hp : p ∉ S)
    (ho : regular_radius S p R) (hu : ∀ x ∈ S ∩ closedBall p R, ContDiffAt ℝ 1 u x)
    (ht : regular_height S p R u t) (x : E3) (hx : x ∈ S ∩ closedBall p R) :
    ∃ (f : E3 → ℝ) (L M P : E3 →L[ℝ] ℝ),
      HasStrictFDerivAt f L x ∧ L ≠ 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) ∧
      HasStrictFDerivAt (fun y => R - dist y p) M x ∧
      HasStrictFDerivAt (fun y => u y - t) P x ∧
      (R - dist x p = 0 → Function.Surjective (L.prod M)) ∧
      (u x - t = 0 → Function.Surjective (L.prod P)) ∧
      (R - dist x p = 0 → u x - t = 0 → Function.Surjective (L.prod (M.prod P))) := by
  obtain ⟨f, hf⟩ := hs x hx.1
  obtain ⟨hfd, hL⟩ := strict_surface_equation hf
  have hxp : x ≠ p := fun he => hp (he ▸ hx.1)
  have hc : ContDiffAt ℝ 1 (fun y => dist y p) x :=
    contDiffAt_id.dist ℝ contDiffAt_const hxp
  let M := fderiv ℝ (fun y => dist y p) x
  have hm : HasStrictFDerivAt (fun y => dist y p) M x :=
    hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hn := (hu x hx).hasStrictFDerivAt
    ((hu x hx).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have htrans (h : R - dist x p = 0) : Function.Surjective ((fderiv ℝ f x).prod (-M)) := by
    obtain ⟨v, hv, hmv⟩ := ho _ hx.1 (sub_eq_zero.mp h).symm f hf
    exact transverse_coordinates hL hv (show (-M) v ≠ 0 from neg_ne_zero.mpr hmv)
  refine ⟨f, _, -M, _, hfd, hL, hf.2.2, hm.const_sub R, hn.sub_const t, htrans, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, hnv, _⟩ := ht _ hx (sub_eq_zero.mp h) f hf
    exact transverse_coordinates hL hv hnv
  · intro hg h
    obtain ⟨v, hv, hnv, hmv⟩ := ht _ hx (sub_eq_zero.mp h) f hf
    refine transverse_corner_coordinates (htrans hg) hv ?_ hnv
    exact neg_eq_zero.mpr (hmv (sub_eq_zero.mp hg).symm)

/-- The only smoothness needed of the height in the chart construction
is C¹. At a corner one also uses regularity on the original boundary. -/
theorem charted_superlevel (hs : embedded_surface S) (hp : p ∉ S)
    (ho : regular_radius S p R) (hu : ∀ x ∈ S ∩ closedBall p R, ContDiffAt ℝ 1 u x)
    (ht : regular_height S p R u t) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (superlevel S p R u t)) := by
  apply charted_regular_double_cut (S := S) (g := fun y => R - dist y p)
    (h := fun y => u y - t) finrank_euclideanSpace_fin
  · ext x
    simp only [superlevel, mem_inter_iff, mem_closedBall, mem_ofPred_eq, sub_nonneg, and_assoc]
  exact fun x hx => superlevel_transversality hs hp ho hu ht x hx.1

/-- The superlevel really is a compact subsurface component by component,
and all its cut genera are bounded by the same g₀ in the hypothesis. -/
theorem superlevel_genus_sum {g₀ : ℕ} (hg : genus_sum_le (S ∩ closedBall p R) g₀)
    (hs : embedded_surface S) (hp : proper_in S (ball p ρ \ {p})) (hρ : R < ρ)
    (ho : regular_radius S p R) (hu : ∀ x ∈ S ∩ closedBall p R, ContDiffAt ℝ 1 u x)
    (hu' : ContinuousOn u (closedBall p R)) (h0 : u p = 0)
    (ht : regular_height S p R u t) (ht' : 0 < t) :
    let D := superlevel S p R u t
    IsCompact D ∧
    ∃ (_ : Fintype (ConnectedComponents D)) (g : ConnectedComponents D → ℕ),
      (∀ j, is_cut_genus (cut_piece D j) (g j)) ∧ ∑ j, g j ≤ g₀ := by
  intro D
  have ha : closure S ∩ (closedBall p R \ {p}) ⊆ S :=
    fun _ h => hp.2 ⟨h.1, closedBall_subset_ball hρ h.2.1, h.2.2⟩
  have hc : IsCompact D := compact_positive_superlevel (isCompact_closedBall _ _) ha hu' h0 ht'
  have hn : p ∉ S := fun h => (hp.1 h).2 rfl
  exact ⟨hc, genus_of_compact_cut hg (fun _ hx => hx.1) hc
    (charted_superlevel hs hn ho hu ht)⟩

/-- The window, including its outer boundary but excluding the puncture,
is locally path connected even if it is not connected. -/
theorem punctured_window_locally_path_connected (hs : embedded_surface S) (hp : p ∉ S)
    (ho : regular_radius S p R) : LocallyPathConnectedSpace (S ∩ closedBall p R : Set E3) := by
  have he : superlevel S p R (fun _ => 1) 0 = S ∩ closedBall p R := by
    ext x
    simp [superlevel]
  have hc := charted_superlevel (t := 0) (u := fun _ => 1) hs hp ho
    (fun _ _ => contDiffAt_const) (fun _ _ h => (one_ne_zero h).elim)
  rw [he] at hc
  let : ChartedSpace (EuclideanHalfSpace 2) (S ∩ closedBall p R : Set E3) := hc.some
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) _

/-- Adjoining the puncture gives exactly the compact ambient window
needed for the maximum and sliding arguments. -/
theorem compact_filled_window (hp : proper_in S (ball p ρ \ {p})) (hρ : R < ρ) :
    IsCompact (insert p (S ∩ closedBall p R)) := by
  have he : insert p (S ∩ closedBall p R) = insert p (closure S ∩ closedBall p R) := by
    ext x
    constructor
    · exact fun h => h.imp_right fun h => ⟨subset_closure h.1, h.2⟩
    · rintro (rfl | ⟨hx, hxR⟩)
      · exact .inl rfl
      by_cases he : x = p
      · exact .inl he
      exact .inr ⟨hp.2 ⟨hx, closedBall_subset_ball hρ hxR, he⟩, hxR⟩
  rw [he]
  exact ((isCompact_closedBall _ _).inter_left isClosed_closure).insert _

end RemovableSingularityLean.FiniteGenus
