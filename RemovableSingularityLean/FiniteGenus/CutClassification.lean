/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CutEuler
public import RemovableSingularityLean.FiniteGenus.EulerEstimate
public import RemovableSingularityLean.FiniteGenus.SuperlevelFaces

/-!
# Euler lower bound without an orientability hypothesis

§3. In the compact surface normal form, take one meridian
in each torus summand. The residual sphere, projective plane or Klein
bottle contributes a nonnegative amount before subtracting boundary
circles. The meridians need not be a maximal system.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

/-- CL-S2 v1 in the external input register. The boundary is specified
in every half-space chart. The number of torus summands gives disjoint
two-sided meridians with connected complement in each component. -/
@[expose] def compact_surface_formula : Prop :=
  ∀ (D B : Set E3), IsCompact D → B ⊆ D →
    (∃ C : ChartedSpace (EuclideanHalfSpace 2) D, ∀ b ∈ C.atlas,
      ∀ w ∈ b.source, (b w).val 0 = 0 ↔ w.val ∈ B) →
    ∀ (_ : Fintype (ConnectedComponents D)), ∃ k r : ConnectedComponents D → ℕ,
      (∀ j, has_handle_system (cut_piece D j) (k j) ∧ r j ≤ 2) ∧
      surfaceEuler D = (∑ j, (2 - (r j : ℤ) - 2 * k j)) -
        (connectedComponentIn B '' B).ncard

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable {S : Set E3} {p : E3} {u : E3 → ℝ} {R ρ t : ℝ} {g₀ : ℕ}
    {ι : Type*} [Finite ι]

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "q" => (Subtype.mk p (mem_insert p W) : K)
local notation "inc" => (inclusion (subset_insert p W))
local notation "U" => (u ∘ (Subtype.val : K → E3))
local notation "Γ" => outer_rim S p R
local notation "V" => level_rim S p R u t

/-- Identify the original boundary count, including corners, before
any rounding or homotopy. The puncture does not occur at positive height. -/
theorem superlevel_faces_count (hs : embedded_surface S) (hn : p ∉ S)
    (ho : regular_radius S p R) (hcu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (htreg : regular_height S p R u t) (h0 : u p = 0) (ht : 0 < t) :
    let D := superlevel S p R u t
    ∃ B : Set E3, B ⊆ D ∧ (∃ C : ChartedSpace (EuclideanHalfSpace 2) D,
      ∀ b ∈ C.atlas, ∀ w ∈ b.source, (b w).val 0 = 0 ↔ w.val ∈ B) ∧
      (connectedComponentIn B '' B).ncard = (connectedComponentIn V '' V).ncard := by
  intro D
  obtain ⟨C, hc⟩ := charted_superlevel_faces hs hn ho hcu htreg
  refine ⟨Subtype.val '' V, ?_, ⟨C, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hu : t ≤ u x.val := hx.elim (fun h => le_of_eq h.symm) (fun h => h.2)
    have hne : x.val ≠ p := by
      intro he
      rw [he, h0] at hu
      exact ht.not_ge hu
    exact ⟨x.property.resolve_left hne, hu⟩
  · intro b hb w hw
    rw [hc b hb w hw]
    constructor
    · intro h
      refine ⟨⟨w.val, Or.inr w.property.1⟩, ?_, rfl⟩
      exact h.imp_right fun h => ⟨h, w.property.2⟩
    · rintro ⟨x, hx, he⟩
      rw [← he]
      exact hx.imp_right And.left
  · rw [← components_in_window IsEmbedding.subtypeVal,
      ncard_image_of_injective _ Subtype.val_injective.image_injective]

/-- The actual rational Euler characteristic satisfies the paper's
lower bound. Classification supplies no bound on any count in the
punctured window. -/
theorem superlevel_euler_bound (hclass : compact_surface_formula)
    (hg : genus_sum_le W g₀) (hs : embedded_surface S)
    (hp : proper_in S (ball p ρ \ {p})) (hρ : R < ρ) (hR : 0 < R)
    (ho : regular_radius S p R)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ regular_radius S p r)
    (hu : ContinuousOn u (closedBall p R)) (ht : 0 < t)
    (hmax : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMax U z)
    (hmin : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMin U z)
    (hslide : ∀ A : Set K, IsOpen A → q ∉ A → Disjoint A Γ → q ∈ closure A →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier A, z ≠ q ∧ U z < a)
    {B : Set K} (hB : B.Finite)
    (hcrit : ∀ z ∈ Γ, IsLocalMaxOn U Γ z ∨ IsLocalMinOn U Γ z → z ∈ B)
    (hreg : t ∉ U '' B)
    {e : ι → Circle × Band → W} (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hlevel : ∀ i z, u (e i (z, mid)).val = t)
    (hcircles : ∀ x ∈ V, Disjoint (connectedComponentIn V x) Γ →
      ∃ i, range (fun z : Circle => inc (e i (z, mid))) = connectedComponentIn V x)
    (h0 : u p = 0) (hcu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (htreg : regular_height S p R u t)
    : -3 * (g₀ : ℤ) - 2 * B.ncard ≤ surfaceEuler (superlevel S p R u t) := by
  have hn : p ∉ S := fun h => (hp.1 h).2 rfl
  let : ChartedSpace ℝ V := (charted_level_rim hs hn ho hcu htreg h0 ht).some
  have hloc : LocallyConnectedSpace V := ChartedSpace.locallyConnectedSpace ℝ V
  obtain ⟨_, hb⟩ := regular_rim_count hg hs hp hρ hR ho hi hu ht hmax hmin hslide hB
    hcrit hreg he hd hlevel hloc hcircles
  obtain ⟨hD, I, g, hg', hsum⟩ := superlevel_genus_sum hg hs hp hρ ho hcu hu h0 htreg ht
  obtain ⟨T, hT, hface, heq⟩ := superlevel_faces_count hs hn ho hcu htreg h0 ht
  obtain ⟨k, r, hkr, hχ⟩ := hclass _ T hD hT hface I
  have hk : ∑ j, k j ≤ g₀ :=
    (Finset.sum_le_sum (fun j _ => (hg' j).2 _ (hkr j).1)).trans hsum
  have hr : 0 ≤ ∑ j, (2 - (r j : ℤ)) :=
    Finset.sum_nonneg fun j _ => sub_nonneg.mpr (by exact_mod_cast (hkr j).2)
  rw [hχ, heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  omega

end RemovableSingularityLean.FiniteGenus
