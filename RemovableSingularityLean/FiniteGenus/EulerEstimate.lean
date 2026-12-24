/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.Superlevel
public import RemovableSingularityLean.FiniteGenus.CutWindow
public import RemovableSingularityLean.FiniteGenus.RegularBoundary
public import RemovableSingularityLean.FiniteGenus.OuterBoundary

/-!
# The boundary and genus terms of a regular cut

§3. Work on the actual punctured Euclidean window. Its
compactification is obtained by adjoining just the puncture. The estimate
below uses the cut genera. Identification of their Euler expression with
the topological Euler characteristic is a separate classical step.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable {S : Set E3} {p : E3} {u : E3 → ℝ} {R ρ t : ℝ} {g₀ : ℕ}
    {ι : Type*} [Finite ι]

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "q" => (Subtype.mk p (mem_insert p W) : K)
local notation "inc" => (inclusion (subset_insert p W))
local notation "U" => (u ∘ (Subtype.val : K → E3))

/-- The outer boundary in the compactified window. -/
@[expose] def outer_rim (S : Set E3) (p : E3) (R : ℝ) :
    Set (insert p (S ∩ closedBall p R) : Set E3) :=
  {x | dist x.val p = R}

/-- The original boundary trace and the signed height level together. -/
@[expose] def level_rim (S : Set E3) (p : E3) (R : ℝ) (u : E3 → ℝ) (t : ℝ) :
    Set (insert p (S ∩ closedBall p R) : Set E3) :=
  {x | u x.val = t} ∪ (outer_rim S p R ∩ {x | t ≤ u x.val})

local notation "Γ" => outer_rim S p R
local notation "V" => level_rim S p R u t


/-- With the regularity of the cut on both S and Γ, its entire boundary
in the compactified window is a topological curve, including the corners. -/
theorem charted_level_rim (hs : embedded_surface S) (hp : p ∉ S)
    (ho : regular_radius S p R) (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (htreg : regular_height S p R u t) (h0 : u p = 0) (ht : 0 < t) :
    Nonempty (ChartedSpace ℝ V) := by
  let D := (Subtype.val : K → E3) '' V
  have he : D = {y ∈ S | (R - dist y p = 0 ∧ 0 ≤ u y - t) ∨
      (u y - t = 0 ∧ 0 ≤ R - dist y p)} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hh : t ≤ u z.val := hz.elim (fun h => (show u z.val = t from h).ge) (fun h => h.2)
      have hn : z.val ≠ p := fun h => ht.not_ge (by rwa [h, h0] at hh)
      have hx : z.val ∈ W := z.property.resolve_left hn
      refine ⟨hx.1, ?_⟩
      rcases hz with h | ⟨h, _⟩
      · exact .inr ⟨sub_eq_zero.mpr h, sub_nonneg.mpr (mem_closedBall.mp hx.2)⟩
      · exact .inl ⟨sub_eq_zero.mpr (Eq.symm h), sub_nonneg.mpr hh⟩
    · rintro ⟨hx, h⟩
      have hr : dist x p ≤ R := h.elim
        (fun h => (sub_eq_zero.mp h.1).ge) (fun h => sub_nonneg.mp h.2)
      let z : K := ⟨x, .inr ⟨hx, mem_closedBall.mpr hr⟩⟩
      refine ⟨z, ?_, rfl⟩
      rcases h with ⟨h, hh⟩ | ⟨h, _⟩
      · exact .inr ⟨(sub_eq_zero.mp h).symm, sub_nonneg.mp hh⟩
      · exact .inl (sub_eq_zero.mp h)
  have hc : Nonempty (ChartedSpace ℝ D) := by
    apply charted_cut_outline (g := fun y => R - dist y p)
      (h := fun y => u y - t) finrank_euclideanSpace_fin he
    intro x hx
    rw [he] at hx
    have hr : dist x p ≤ R := hx.2.elim
      (fun h => (sub_eq_zero.mp h.1).ge) (fun h => sub_nonneg.mp h.2)
    obtain ⟨f, L, M, P, hf, _, hrest⟩ :=
      superlevel_transversality hs hp ho hu htreg x ⟨hx.1, mem_closedBall.mpr hr⟩
    exact ⟨f, L, M, P, hf, hrest⟩
  let : ChartedSpace ℝ D := hc.some
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage V).symm.chartedSpace⟩

private theorem window_range (hp : p ∉ S) : range inc = {q}ᶜ := by
  rw [range_inclusion]
  ext x
  constructor
  · intro hx h
    change x.val ∈ W at hx
    rw [mem_singleton_iff.mp h] at hx
    exact hp hx.1
  · intro hx
    exact x.property.resolve_left (fun h => hx (mem_singleton_iff.mpr (Subtype.ext h)))

/-- The two contributions to the boundary count use the very same
critical set B. This is the unsigned count on Γ for either height sign. -/
theorem regular_rim_count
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
    (hloc : LocallyConnectedSpace V)
    (hcircles : ∀ x ∈ V, Disjoint (connectedComponentIn V x) Γ →
      ∃ i, range (fun z : Circle => inc (e i (z, mid))) = connectedComponentIn V x) :
    (connectedComponentIn V '' V).Finite ∧
      (connectedComponentIn V '' V).ncard ≤ g₀ + 2 * B.ncard := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_filled_window hp hρ)
  have hn : p ∉ S := fun h => (hp.1 h).2 rfl
  have : LocallyPathConnectedSpace W := punctured_window_locally_path_connected hs hn ho
  have hU : Continuous U := by
    refine continuousOn_iff_continuous_domRestrict.mp (hu.mono ?_)
    rintro x (rfl | hx)
    · exact mem_closedBall_self hR.le
    · exact hx.2
  have hΓ : IsClosed Γ :=
    isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const
  have hq : q ∉ Γ := by
    intro h
    exact hR.ne ((dist_self p).symm.trans h)
  have hcv : IsCompact V :=
    ((isClosed_eq hU continuous_const).union
      (hΓ.inter (isClosed_le continuous_const hU))).isCompact
  have htrace (z) (hz : z ∈ Γ) : z ∈ V ↔ t ≤ U z :=
    ⟨fun h => h.elim (fun h => (show U z = t from h).ge) (fun h => h.2),
      fun h => .inr ⟨hz, h⟩⟩
  have hcount := level_circle_count hg
    (subsurface_exhaustion_of_regular_radii hs hp hR hρ ho hi)
    (IsEmbedding.inclusion (subset_insert p W)) (window_range hn)
    he hd hlevel hU ht hmax hmin hslide hΓ hq hB hcrit hreg
  obtain ⟨hf, hb⟩ := count_boundary_components hcv hU hΓ htrace hB
    (fun z hz h => hcrit z hz (.inl h))
    (fun i => range fun z : Circle => inc (e i (z, mid))) hcircles
  exact ⟨hf, by omega⟩

/-- Euler lower bound on the actual regular superlevel, given the
classification identity relating χ to the cut genera and its boundary.
No gluing rank or prior genus estimate for the cut occurs as input. -/
theorem euler_lower_bound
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
    {χ : ℤ}
    (heuler : let D := superlevel S p R u t
              ∀ (_ : Fintype (ConnectedComponents D)) (g : ConnectedComponents D → ℕ),
                (∀ j, is_cut_genus (cut_piece D j) (g j)) →
                χ = 2 * (Nat.card (ConnectedComponents D) : ℤ) - 2 * (∑ j, g j : ℕ) -
                  (connectedComponentIn V '' V).ncard) :
    -3 * (g₀ : ℤ) - 2 * B.ncard ≤ χ := by
  have hn : p ∉ S := fun h => (hp.1 h).2 rfl
  let : ChartedSpace ℝ V := (charted_level_rim hs hn ho hcu htreg h0 ht).some
  have hloc : LocallyConnectedSpace V := ChartedSpace.locallyConnectedSpace ℝ V
  obtain ⟨_, hb⟩ := regular_rim_count hg hs hp hρ hR ho hi hu ht hmax hmin hslide hB
    hcrit hreg he hd hlevel hloc hcircles
  obtain ⟨_, I, g, hg', hsum⟩ := superlevel_genus_sum hg hs hp hρ ho hcu hu h0 htreg ht
  have heq := heuler I g hg'
  omega

end RemovableSingularityLean.FiniteGenus
