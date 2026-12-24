/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.CutClassification
public import RemovableSingularityLean.FiniteGenus.FoldNegative

/-!
# Regular exhaustion for both signs of the same height

§3. The boundary count and critical set are unchanged by
negating the height. Regular cuts use one common finite-genus bound. Compute the winding
sum on the regular model and the genus on the original superlevel.
-/

public section

open Set Metric Topology Filter ContinuousMap

namespace RemovableSingularityLean.FiniteGenus

section

variable {S : Set E3} {p : E3} {u : E3 → ℝ} {R ρ : ℝ} {g₀ : ℕ}

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)
local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "q" => (Subtype.mk p (mem_insert p W) : K)
local notation "U" => (u ∘ (Subtype.val : K → E3))
local notation "Γ" => outer_rim S p R
local notation "B" => rim_critical S p R u
local notation "Z" => surface_critical S p R u

/-- The outstanding geometric construction for the interior level
circles. The embeddings are required in the original punctured window. -/
@[expose] def level_annuli (S : Set E3) (p : E3) (R : ℝ) (u : E3 → ℝ) (t : ℝ) : Prop :=
  let A := S ∩ closedBall p R
  let r := level_rim S p R u t
  ∃ (n : ℕ) (e : Fin n → Circle × Band → A),
    (∀ i, IsOpenEmbedding (e i)) ∧
    Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
    (∀ i z, u (e i (z, mid)).val = t) ∧
    (∀ x ∈ r, Disjoint (connectedComponentIn r x) (outer_rim S p R) →
      ∃ i, range (fun z : Circle => Set.inclusion (subset_insert p A) (e i (z, mid))) =
        connectedComponentIn r x)

/-- PH-S2 v1 in the external input register. The tangent field and
its local windings are part of the hypothesis of this classical formula. -/
@[expose] def outward_index_formula : Prop :=
  ∀ (A : Set (E3 × ℝ)) (F : E3 × ℝ → E3 × ℝ) (j : ℤ),
    outward_winding_sum A F j → j = surfaceEuler A

/-- Exhaust the positive side by actual regular thresholds. -/
private theorem positive_critical_count (hclass : compact_surface_formula)
    (hph : outward_index_formula) (hg : genus_sum_le W g₀) (hs : embedded_surface S)
    (hp : proper_in S (ball p ρ \ {p})) (hρ : R < ρ) (hR : 0 < R)
    (ho : regular_radius S p R) (hu : ContinuousOn u (closedBall p R)) (h0 : u p = 0)
    (hcu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (hmax : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMax U z)
    (hmin : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMin U z)
    (hslide : ∀ A : Set K, IsOpen A → q ∉ A → Disjoint A Γ → q ∈ closure A →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier A, z ≠ q ∧ U z < a)
    (hlocal : ∀ x ∈ W, ∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite)
    (hb : (B).Finite)
    (hcircles : ∀ t : ℝ, 0 < t → regular_height S p R u t → t ∉ U '' B →
      level_annuli S p R u t)
    (hfield : ∀ t : ℝ, 0 < t → regular_height S p R u t → IsCompact (superlevel S p R u t) →
      {x ∈ Z | t ≤ u x}.Finite →
      ∃ (A : Set (E3 × ℝ)) (F : E3 × ℝ → E3 × ℝ) (j : ℤ),
        Nonempty ((superlevel S p R u t) ≃ₕ A) ∧ outward_winding_sum A F j ∧
        j ≤ ((B).ncard : ℤ) - {x ∈ Z | t ≤ u x}.ncard) :
    {x ∈ Z | 0 < u x}.Finite ∧ {x ∈ Z | 0 < u x}.ncard ≤ 3 * g₀ + 3 * (B).ncard := by
  apply finite_ncard_le_of_superlevels
  intro ε hε
  obtain ⟨r, hr, h, hreg, ha, hc, hz⟩ :=
    exists_regular_height_cut hp hρ hu h0 hlocal hb hε
  obtain ⟨n, e, he, hd, hl, hcov⟩ := hcircles r hr hreg ha
  obtain ⟨A, F, j, ⟨hmodel⟩, hwind, hsum⟩ := hfield r hr hreg hc hz
  have heuler := superlevel_euler_bound hclass hg hs hp hρ hR ho
    (fun _ h => exists_regular_radius_between hs p h) hu hr hmax hmin hslide hb
    (rim_extreme_critical hs hR ho hcu) ha he hd hl hcov h0 hcu hreg
  rw [hph A F j hwind, ← surfaceEuler_eq_of_homotopy hmodel] at hsum
  exact ⟨r, hr, h.le, hz, by omega⟩

end

variable {S : Set E3} {R ρ : ℝ} {g₀ : ℕ} {L : E3 × E3 → ℝ} {e : E3}
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "u" => (fun x : E3 => L (x, e))
local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "K" => (insert (0 : E3) W : Set E3)
local notation "q" => (Subtype.mk (0 : E3) (mem_insert 0 W) : K)
local notation "U" => (u ∘ (Subtype.val : K → E3))
local notation "Γ" => outer_rim S 0 R
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u

/-- §3. Both signs use the same height family, saddle Hessians,
simple rim zeros and genus bound. No numerical index data are required. -/
theorem signed_critical_count (hclass : compact_surface_formula) (hph : outward_index_formula)
    {ℓ : ℝ → E3 → ℝ} (hg : genus_sum_le W g₀) (hs : embedded_surface S)
    (hp : proper_in S (ball 0 ρ \ {0})) (hρ : R < ρ) (hR : 0 < R)
    (ho : regular_radius S 0 R) (hu : ContinuousOn u (closedBall 0 R)) (h0 : u 0 = 0)
    (hcu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (hmax : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMax U z)
    (hmin : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMin U z)
    (hslide : ∀ v : E3 → ℝ, (v = u ∨ v = -u) →
      ∀ A : Set K, IsOpen A → q ∉ A → Disjoint A Γ → q ∈ closure A →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier A, z ≠ q ∧ v z.val < a)
    (hlocal : ∀ x ∈ W, ∃ V ∈ 𝓝[W] x, (Z ∩ V).Finite)
    (hb : (B).Finite) (hnz : ∀ z ∈ Z, u z ≠ 0)
    (hcircles : ∀ v : E3 → ℝ, (v = u ∨ v = -u) → ∀ t : ℝ, 0 < t →
      regular_height S 0 R v t → t ∉ (v ∘ Subtype.val) '' rim_critical S 0 R v →
      level_annuli S 0 R v t)
    (hN : ∀ x ∈ W, ContDiffAt ℝ 1 (sphereDiskNormal L) (x, e))
    (hoff : ∀ x ∈ Z, dist x 0 < R)
    (hsimple : ∀ y ∈ B, simple_spherical_rim_zero S R L e y.val)
    (hgrad : ∀ x ∈ Z, gradient u x ≠ 0)
    (hgraph : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ℓ (u y) y = 0)
    (hℓ : ∀ x ∈ Z, ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hc : ∀ x ∈ Z, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x))
    (hτ : ∀ x ∈ Z, fderiv ℝ (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x) (0, 1) < 0)
    (hd : ∀ x ∈ Z, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, u x))
    (hhess : ∀ x ∈ Z, ∃ (n : E3) (φ : Plane → E3) (b : Module.Basis (Fin 2) ℝ Plane),
      normal_chart S x n φ ∧ (Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (b i) (b j)).det < 0) :
    (Z).Finite ∧ (Z).ncard ≤ 6 * g₀ + 6 * (B).ncard := by
  have hn0 : (0 : E3) ∉ S := fun h => (hp.1 h).2 rfl
  have hpos := positive_critical_count hclass hph hg hs hp hρ hR ho hu h0 hcu hmax hmin
    (hslide _ (.inl rfl)) hlocal hb (hcircles _ (.inl rfl))
  have hf' : {x ∈ Z | 0 < u x}.Finite ∧
      {x ∈ Z | 0 < u x}.ncard ≤ 3 * g₀ + 3 * (B).ncard := by
    apply hpos
    intro t _ ht hcomp hk
    obtain ⟨d, hdp, hall⟩ := folded_saddle_winding hs hn0 hR ho ht hcomp hcu hN
      hoff hb hk hsimple hgrad hgraph hℓ hc hτ hd hhess
    obtain ⟨he, c, j, _, hw, hle⟩ := hall d hdp le_rfl
    exact ⟨_, _, j, he, hw, hle⟩
  obtain ⟨hf, hp'⟩ := hf'
  have hn : (rim_critical S 0 R (-u)).Finite := by rw [rim_critical_neg]; exact hb
  have hm : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMax ((-u) ∘ Subtype.val) z := by
    intro z hne hz hh
    exact hmin z hne hz (by simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using hh.neg)
  have hl : ∀ z ≠ q, z ∉ Γ → ¬ IsLocalMin ((-u) ∘ Subtype.val) z := by
    intro z hne hz hh
    exact hmax z hne hz (by simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using hh.neg)
  have hneg := positive_critical_count hclass hph hg hs hp hρ hR ho hu.neg (by simp [h0])
    (fun x hx => (hcu x hx).neg) hm hl (hslide _ (.inr rfl))
    (by rw [surface_critical_neg]; exact hlocal) hn (hcircles _ (.inr rfl))
  rw [surface_critical_neg, rim_critical_neg] at hneg
  specialize hneg (by
    intro t _ ht hcomp hk
    obtain ⟨d, hdp, hall⟩ := negative_folded_saddle_winding hs hn0 hR ho ht hcomp hcu hN
      hoff hb hk hsimple hgrad hgraph hℓ hc hτ hd hhess
    obtain ⟨he, c, j, _, hw, hle⟩ := hall d hdp le_rfl
    exact ⟨_, _, j, he, hw, hle⟩)
  have hsub : Z ⊆ {x ∈ Z | 0 < u x} ∪ {x ∈ Z | 0 < (-u) x} := by
    intro x hx
    rcases (hnz x hx).lt_or_gt with h | h
    · exact .inr ⟨hx, neg_pos.mpr h⟩
    · exact .inl ⟨hx, h⟩
  have hfin := hf.union hneg.1
  refine ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans ((ncard_union_le _ _).trans ?_)⟩
  exact (Nat.add_le_add hp' hneg.2).trans (by omega)

end RemovableSingularityLean.FiniteGenus
