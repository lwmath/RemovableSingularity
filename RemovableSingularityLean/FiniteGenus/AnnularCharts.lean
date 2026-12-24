/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.RegularCuts
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Regular annuli on the embedded surface

§3. At either boundary the radial differential is nonzero
on the tangent plane. This and the local defining equation produce the
half-space charts for the annular exhaustion.
-/

public section

open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transversality on the surface gives a pair of independent
ambient coordinates. -/
theorem transverse_coordinates {L M : E →L[ℝ] ℝ} (hL : L ≠ 0)
    {v : E} (hv : L v = 0) (hm : M v ≠ 0) : Function.Surjective (L.prod M) := by
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra hn
    exact hL (ContinuousLinearMap.ext fun w => Classical.byContradiction fun h => hn ⟨w, h⟩)
  rintro ⟨a, b⟩
  let u := (a / L w) • w
  have hu : L u = a := by
    unfold u
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  refine ⟨u + ((b - M u) / M v) • v, ?_⟩
  change (L _, M _) = (a, b)
  rw [map_add, hu, map_smul, hv, smul_zero, add_zero, map_add, map_smul M _ v,
    smul_eq_mul, div_mul_cancel₀ _ hm, add_sub_cancel]

variable {S : Set E3} {p : E3} {r R ρ : ℝ}

/-- The radius has nonzero differential along the embedded surface at
every point of the prescribed level. -/
@[expose] def regular_radius (S : Set E3) (p : E3) (r : ℝ) : Prop :=
  ∀ x ∈ S, dist x p = r → ∀ f : E3 → ℝ, defines_surface_at 2 f S x →
    ∃ v, fderiv ℝ f x v = 0 ∧ fderiv ℝ (fun y => dist y p) x v ≠ 0

/-- Turn the ambient regular equation into Euclidean strict derivative
data without imposing a global choice of defining function. -/
theorem strict_surface_equation {f : E3 → ℝ} {x : E3} (hf : defines_surface_at 2 f S x) :
    HasStrictFDerivAt f (fderiv ℝ f x) x ∧ fderiv ℝ f x ≠ 0 := by
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  refine ⟨hc.hasStrictFDerivAt (hc.differentiableAt (by norm_num)).hasFDerivAt
    (by norm_num), ?_⟩
  intro he
  apply hf.2.1
  rw [mfderiv_eq_fderiv, he]
  simp

/-- For regular radii the closed truncated surface has half-space charts.
No assumption on its component count enters. -/
theorem charted_annulus (hs : embedded_surface S) (hr : 0 < r) (hrR : r < R)
    (hi : regular_radius S p r) (ho : regular_radius S p R) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) (S ∩ (closedBall p R \ ball p r) : Set E3)) := by
  apply charted_regular_double_cut (S := S) (g := fun y => dist y p - r)
    (h := fun y => R - dist y p) finrank_euclideanSpace_fin
  · ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, mem_ofPred_eq,
      sub_nonneg]
    exact and_congr_right fun _ => and_comm
  rintro x ⟨hxS, _, hn⟩
  obtain ⟨f, hf⟩ := hs x hxS
  obtain ⟨hfd, hL⟩ := strict_surface_equation hf
  have hxp : x ≠ p := fun he => hn (he.symm ▸ mem_ball_self hr)
  have hc : ContDiffAt ℝ 1 (fun y => dist y p) x :=
    contDiffAt_id.dist ℝ contDiffAt_const hxp
  let M := fderiv ℝ (fun y => dist y p) x
  have hm : HasStrictFDerivAt (fun y => dist y p) M x :=
    hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  refine ⟨f, _, M, -M, hfd, hL, hf.2.2, hm.sub_const r, hm.const_sub R, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv, hmv⟩ := hi _ hxS (sub_eq_zero.mp h) f hf
    exact transverse_coordinates hL hv hmv
  · intro h
    obtain ⟨v, hv, hmv⟩ := ho _ hxS (sub_eq_zero.mp h).symm f hf
    exact transverse_coordinates hL hv (show (-M) v ≠ 0 from neg_ne_zero.mpr hmv)
  · intro h h'
    exact (hrR.ne ((sub_eq_zero.mp h).symm.trans (sub_eq_zero.mp h').symm)).elim

/-- The actual exhaustion input to the level-circle count, obtained
from properness, the outer regular radius and cofinal inner regular radii. -/
theorem subsurface_exhaustion_of_regular_radii
    (hs : embedded_surface S) (hp : proper_in S (ball p ρ \ {p}))
    (hR : 0 < R) (hρ : R < ρ) (ho : regular_radius S p R)
    (hi : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ regular_radius S p r) :
    ∀ K ⊆ S ∩ closedBall p R, IsCompact K → IsConnected K →
      ∃ C, compact_subsurface C (S ∩ closedBall p R) ∧ K ⊆ C := by
  apply annular_subsurface_exhaustion hp hρ
  intro ε hε
  obtain ⟨r, hr, h, hreg⟩ := hi _ (lt_min hR hε)
  exact ⟨r, hr, (lt_min_iff.mp h).2, charted_annulus hs hr (lt_min_iff.mp h).1 hreg ho⟩

end RemovableSingularityLean.FiniteGenus
