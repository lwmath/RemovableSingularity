/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarFold
public import RemovableSingularityLean.FiniteGenus.CollarFoldRegular
public import RemovableSingularityLean.FiniteGenus.CollarLift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# A tangent field on the regular folded cut

§3. At a foot x set N equal to the tangential gradient of
the cut function. In the folded coordinates the tangent equation is
⟪N,v⟫ = σ b. Lift the actual glued field to this kernel. Turn off the
horizontal correction near the interior zeros. On the entire strip
including the seam the field is exactly the product splitting.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {hs : embedded_surface S} {g u : E3 → ℝ} {c ε : ℝ} {z : E3 × ℝ}

local notation "D" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y ≤ 0)
local notation "Y" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y = 0)
local notation "M" => collaredCut D Y
local notation "X" => cutField hs u ε
local notation "η" => outerNormal hs g
local notation "V" => gluedField X η c
local notation "N" => (fun x => surfaceProjection hs x (gradient g x))
local notation "k" => (fun x => max (‖X x‖ - c) 0)
local notation "Z" => foldedCut S g

/-- The extension in ambient coordinates on the regular level set. -/
@[expose] noncomputable def foldedField (hs : embedded_surface S)
    (g u : E3 → ℝ) (ε c : ℝ) (z : E3 × ℝ) : E3 × ℝ :=
  collarLift (surfaceProjection hs z.1 (gradient g z.1))
    (gluedField (cutField hs u ε) (outerNormal hs g) c (foldBack z))
    (max (‖cutField hs u ε z.1‖ - c) 0) (foldSpeed z.2)

local notation "W" => foldedField hs g u ε c

private theorem fold_regular (hz : z ∈ Z) (hn : ∀ x ∈ Y, N x ≠ 0)
    (hcut : ∀ x ∈ Y, c < ‖X x‖) :
    0 < foldSpeed z.2 ∨ (0 < k z.1 ∧ N z.1 ≠ 0) := by
  rcases lt_or_ge z.2 0 with h | h
  · exact .inl (foldSpeed_pos_iff.mpr h)
  have he := foldedCut_edge hz h
  exact .inr ⟨lt_max_of_lt_left (sub_pos.mpr (hcut _ he)), hn _ he⟩

variable (hs) in
private theorem fold_gradient
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) :
    ContinuousOn N D := by
  intro x hx
  obtain ⟨ν, hc, he⟩ := local_projection_normal hs hx.1
  have hv : ContinuousAt (gradient g) x :=
    (toDual ℝ E3).symm.continuous.continuousAt.comp ((hg x hx).continuousAt_fderiv one_ne_zero)
  have hh := hv.sub ((hv.inner (𝕜 := ℝ) hc.continuousAt).smul hc.continuousAt)
  refine hh.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with y hy hy'
  exact (hy hy'.1).2.1 _

variable (hs) in
theorem foldedField_continuous
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (hn : ∀ x ∈ Y, N x ≠ 0)
    (hN : ∀ x ∈ D, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hcut : ∀ x ∈ Y, c < ‖X x‖) (hV : ContinuousOn V M) :
    ContinuousOn W Z := by
  have hm : MapsTo Prod.fst Z D := fun _ h => foldedCut_fst h
  have hx : ContinuousOn X D := fun x h =>
    (cutField_contDiffWithinAt hs h.1 (hN x h)).continuousWithinAt.mono (fun _ h => h.1)
  have hk : ContinuousOn k D := fun x h =>
    ((hx x h).norm.sub (continuousWithinAt_const (b := c))).max continuousWithinAt_const
  have hb : Continuous foldBack := continuous_fst.prodMk (continuous_snd.max continuous_const)
  have ha := (fold_gradient hs hg).comp continuousOn_fst hm
  have hv := hV.comp hb.continuousOn (foldBack_mapsTo S g)
  have ht : ContinuousOn (fun z : E3 × ℝ => foldSpeed z.2) Z :=
    (continuous_foldSpeed.comp continuous_snd).continuousOn
  have h := ha.prodMk (hv.prodMk ((hk.comp continuousOn_fst hm).prodMk ht))
  intro z hz
  exact (collarLift_continuousAt (V (foldBack z)) (le_max_right _ _)
    (foldSpeed_nonneg z.2) (fold_regular hz hn hcut)).comp_continuousWithinAt
      (f := fun y : E3 × ℝ => (N y.1, V (foldBack y), k y.1, foldSpeed y.2)) (h z hz)

variable (hs) in
/-- The actual local equations are regular across the seam. The
ambient field is in their joint tangent kernel. -/
theorem foldedField_tangent
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) (hn : ∀ x ∈ Y, N x ≠ 0)
    (hcut : ∀ x ∈ Y, c < ‖X x‖) (hz : z ∈ Z) :
    ∃ f : E3 → ℝ, defines_surface_at 2 f S z.1 ∧
      let H := fun y : E3 × ℝ => (f y.1, foldLevel g y)
      (∀ᶠ y in 𝓝 z, y ∈ Z ↔ H y = 0 ∧ y.2 ≤ 1) ∧
      ContDiffAt ℝ 1 H z ∧ Function.Surjective (fderiv ℝ H z) ∧
      fderiv ℝ H z (W z) = 0 := by
  have hx := foldedCut_fst hz
  obtain ⟨f, hf⟩ := hs _ hx.1
  have hr := fold_regular hz hn hcut
  have ht : z.2 < 0 ∨ N z.1 ≠ 0 := hr.imp foldSpeed_pos_iff.mp And.right
  obtain ⟨hc, hsur, he⟩ := folded_graph_regular (z := z) hs hx.1 hf (hg _ hx) ht
  refine ⟨f, hf, ?_⟩
  intro H
  refine ⟨?_, hc, hsur, ?_⟩
  · filter_upwards [continuousAt_fst.eventually hf.2.2] with y hy
    change (y.1 ∈ S ∧ foldLevel g y = 0 ∧ y.2 ≤ 1) ↔
      (f y.1, foldLevel g y) = ((0 : ℝ), (0 : ℝ)) ∧ y.2 ≤ 1
    rw [hy, Prod.mk.injEq, and_assoc]
  have hN : fderiv ℝ f z.1 (N z.1) = 0 := by
    change fderiv ℝ f z.1 (surfaceProjection hs z.1 _) = 0
    rw [surfaceProjection_of_equation hs hx.1 hf]
    exact (fderiv ℝ f z.1).ker.starProjection_apply_mem _
  have hv := seam_glued_tangent hs (foldBack_mem hz) hf hn u ε c
  have hw : fderiv ℝ f z.1 (W z).1 = 0 := collarLift_tangent hN hv _ _
  have hi : fderiv ℝ g z.1 (W z).1 = ⟪N z.1, (W z).1⟫ := by
    change fderiv ℝ g z.1 _ = ⟪surfaceProjection hs z.1 _, _⟫
    rw [← inner_gradient_left, surfaceProjection_of_equation hs hx.1 hf]
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero (K := (fderiv ℝ f z.1).ker) _ _ hw
  change fderiv ℝ (fun y : E3 × ℝ => (f y.1, g y.1 + (min y.2 0) ^ 2)) z (W z) = 0
  rw [he, hw, hi]
  exact Prod.ext rfl (sub_eq_zero.mpr (collarLift_inner _ (le_max_right _ _)
    (foldSpeed_nonneg _) hr))

theorem foldedField_zero (hz : z ∈ Z) (hn : ∀ x ∈ Y, N x ≠ 0)
    (hcut : ∀ x ∈ Y, c < ‖X x‖) : W z = 0 ↔ V (foldBack z) = 0 :=
  collarLift_eq_zero _ (le_max_right _ _) (foldSpeed_nonneg _) (fold_regular hz hn hcut)

/-- On the full closed collar the field agrees with the specified
tangential component and vertical speed, including at the seam. -/
theorem foldedField_strip (hz : z ∈ Z) (hn : ∀ x ∈ Y, N x ≠ 0)
    (hcut : ∀ x ∈ Y, c < ‖X x‖) (ha : 0 ≤ z.2) :
    W z = collarSplit (η z.1) (V z) := by
  have he := foldedCut_edge hz ha
  have hk : 0 < k z.1 := lt_max_of_lt_left (sub_pos.mpr (hcut _ he))
  have hb : foldBack z = z := Prod.ext rfl (max_eq_left ha)
  have hσ : foldSpeed z.2 = 0 := by rw [foldSpeed, min_eq_right ha, mul_zero]
  rw [foldedField, hb, hσ]
  exact collarLift_split _ hk (hn _ he)

/-- The horizontal projection is a local coordinate on the negative
part. Near an interior zero its field is the original base field. -/
theorem foldedField_near_zero (hz : z ∈ Z) (hc : 0 < c)
    (hn : ∀ x ∈ Y, N x ≠ 0) (hcut : ∀ x ∈ Y, c < ‖X x‖)
    (hN : ∀ x ∈ D, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (ha : z.2 < 0) (hzero : W z = 0) :
    ∀ᶠ y in 𝓝[Z] z, y.2 < 0 ∧ (W y).1 = V (y.1, 0) := by
  have hx := foldedCut_fst hz
  have hb : foldBack z = (z.1, 0) := Prod.ext rfl (max_eq_right ha.le)
  have he := (foldedField_zero hz hn hcut).mp hzero
  rw [hb, gluedField_base, seamField_eq_zero hc] at he
  have ht : ContinuousWithinAt (X ∘ Prod.fst) Z z :=
    (cutField_contDiffWithinAt hs hx.1 (hN _ hx)).continuousWithinAt.comp
      continuousWithinAt_fst (fun _ h => (foldedCut_fst h).1)
  have hs' : ‖(X ∘ Prod.fst) z‖ < c := by rw [Function.comp_apply, he, norm_zero]; exact hc
  filter_upwards [ht.norm (gt_mem_nhds hs'),
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd (gt_mem_nhds ha))] with y hy hy'
  have hy₀ : y.2 < 0 := hy'
  have hy₁ : k y.1 = 0 := max_eq_right (sub_nonpos.mpr (le_of_lt hy))
  have hy₂ : foldBack y = (y.1, 0) := Prod.ext rfl (max_eq_right hy₀.le)
  refine ⟨hy₀, ?_⟩
  unfold foldedField
  rw [hy₂, show max (‖X y.1‖ - c) 0 = 0 from hy₁,
    collarLift_base _ _ (foldSpeed_pos_iff.mpr hy₀)]

end RemovableSingularityLean.FiniteGenus
