/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.EulerEstimate
import RemovableSingularityLean.FiniteGenus.RegularCuts

/-!
# Height coordinates near a regular level

§3. Away from the outer rim and the added point, the
compactified window has the local equation of the surface. Keep
the signed height as a coordinate, so its zero line describes the
chosen relatively open part of the level.
-/

public section

open Set Metric Topology Filter

namespace RemovableSingularityLean.FiniteGenus

private theorem transverse_height_chart {D : Set E3} {x : D} {f g : E3 → ℝ}
    {L M : E3 →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L x.val)
    (hg : HasStrictFDerivAt g M x.val) (hr : Function.Surjective (L.prod M))
    (hD : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ f y = 0) :
    ∃ b : OpenPartialHomeomorph D (ℝ × ℝ), x ∈ b.source ∧
      ∀ y ∈ b.source, (b y).1 = g y.val := by
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ) hr (by simp [E3, Module.finrank_prod])
  let A := (LinearEquiv.ofBijective ((L.prod M).prod Q).toLinearMap hQ).toContinuousLinearEquiv
  let i := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  have he : HasStrictFDerivAt (fun y => (f y, g y, Q y))
      (A.trans i : E3 →L[ℝ] ℝ × ℝ × ℝ) x.val :=
    i.toContinuousLinearMap.hasStrictFDerivAt.comp x.val
      ((hf.prodMk hg).prodMk Q.hasStrictFDerivAt)
  let j : ℝ × ℝ → ℝ × ℝ × ℝ := Prod.mk 0
  have hj : IsEmbedding j := isEmbedding_prodMkRight _
  have hm : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ (f y, g y, Q y) ∈ range j := by
    filter_upwards [hD] with y hy
    rw [hy]
    exact ⟨fun h => ⟨(g y, Q y), Prod.ext h.symm rfl⟩,
      fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
  obtain ⟨b, hb, hc⟩ := chart_of_embedded_model_coords (x := x) hj
    he.mem_toOpenPartialHomeomorph_source hm
  exact ⟨b, hb, fun y hy => congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (hc y hy)⟩

variable {S : Set E3} {p : E3} {R t : ℝ} {u : E3 → ℝ}

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "V" => level_rim S p R u t
local notation "Γ" => outer_rim S p R

/-- The selected part of the rim is exactly the zero line in the chart.
The first coordinate equals the height difference throughout the source. -/
theorem level_coordinates (hs : embedded_surface S) (hn : p ∉ S)
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x) (htreg : regular_height S p R u t)
    {C : Set K} (hC : IsOpen ((Subtype.val : V → K) ⁻¹' C)) (hCV : C ⊆ V)
    (hdis : Disjoint C Γ) (h0 : u p = 0) (ht : 0 < t) (x : K) (hx : x ∈ C) :
    ∃ b : OpenPartialHomeomorph K (ℝ × ℝ), x ∈ b.source ∧
      ∀ y ∈ b.source, (y ∈ C ↔ (b y).1 = 0) ∧ (b y).1 = u y.val - t := by
  have hlevel (y : K) (hy : y ∈ C) : u y.val = t :=
    (hCV hy).resolve_right (fun h => disjoint_left.mp hdis hy h.1)
  have hxW : x.val ∈ W := x.property.resolve_left (by
    intro he
    have h := hlevel x hx
    rw [he, h0] at h
    exact ht.ne h)
  have hne : x.val ≠ p := fun h => hn (h ▸ hxW.1)
  have hball : x.val ∈ ball p R := mem_ball.mpr
    ((mem_closedBall.mp hxW.2).lt_of_ne (fun he => disjoint_left.mp hdis hx he))
  obtain ⟨f, hf⟩ := hs _ hxW.1
  obtain ⟨hdf, hL⟩ := strict_surface_equation hf
  obtain ⟨v, hv, hv', _⟩ := htreg _ hxW (hlevel x hx) f hf
  have hK : ∀ᶠ y in 𝓝 x.val, y ∈ K ↔ f y = 0 := by
    filter_upwards [hf.2.2, eventually_ne_nhds hne, isOpen_ball.mem_nhds hball] with y hy hy' hb
    exact ⟨fun h => hy.mp (h.resolve_left hy').1,
      fun h => Or.inr ⟨hy.mpr h, ball_subset_closedBall hb⟩⟩
  have hd := (hu _ hxW).hasStrictFDerivAt ((hu _ hxW).differentiableAt one_ne_zero).hasFDerivAt
    one_ne_zero
  obtain ⟨b, hb, hc⟩ := transverse_height_chart (x := x) hdf (hd.sub_const t)
    (transverse_coordinates hL hv hv') hK
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp hC
  have ho (y : K) (hy : y ∈ V) : y ∈ O ↔ y ∈ C := Set.ext_iff.mp he ⟨y, hy⟩
  refine ⟨b.restrOpen O hO, ⟨hb, (ho x (hCV hx)).mpr hx⟩, ?_⟩
  intro y hy
  have heq : (b y).1 = u y.val - t := hc y hy.1
  refine ⟨?_, heq⟩
  change y ∈ C ↔ (b y).1 = 0
  rw [heq, sub_eq_zero]
  exact ⟨hlevel y, fun h => (ho y (Or.inl h)).mp hy.2⟩

end RemovableSingularityLean.FiniteGenus