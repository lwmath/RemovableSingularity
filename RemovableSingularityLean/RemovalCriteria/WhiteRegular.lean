/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteSeparation
public import RemovableSingularityLean.RemovalCriteria.WhiteRim
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# An interval of regular radii

§3. Assign each critical point to its component of the filled
window. The unique minimum property gives injectivity. This excludes
accumulation at the puncture, without assuming a finite number of ends.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry

local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {R : ℝ}
local notation "D₀" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "W₀" => (insert (0 : E3) D₀)

private theorem radial_finite (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R) (hR' : R < 1)
    (hh : ∀ x ∈ D₀, ∀ n φ, normal_chart S x n φ →
      ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v)
    (hmin : ∀ x ∈ surface_critical S 0 R f₀, ∀ᶠ y in 𝓝[S] x, y ≠ x → ‖x‖ < ‖y‖)
    (hfin : (connectedComponentIn W₀ '' D₀).Finite) :
    (surface_critical S 0 R f₀).Finite := by
  refine hfin.of_injOn (f := connectedComponentIn W₀)
    (fun x hx => mem_image_of_mem _ hx.1) ?_
  intro x hx y hy he
  rcases le_total ‖x‖ ‖y‖ with h | h
  · apply white_component_minimum hs hp hR hR' hh hmin hy x _ h
    rw [← he]
    exact mem_connectedComponentIn (mem_insert_of_mem _ hx.1)
  · symm
    apply white_component_minimum hs hp hR hR' hh hmin hx y _ h
    rw [he]
    exact mem_connectedComponentIn (mem_insert_of_mem _ hy.1)

private theorem radial_regular (hp : proper_in S (ball 0 1 \ {0})) (hR : 0 < R)
    (hfin : (surface_critical S 0 R f₀).Finite) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      surface_critical S 0 r f₀ = ∅ ∧ ∀ t : ℝ, 0 < t → t ≤ r → regular_radius S 0 t := by
  have hn : (0 : E3) ∉ surface_critical S 0 R f₀ := fun h => (hp.1 h.1.1).2 rfl
  obtain ⟨b, hb, hsub⟩ := Metric.mem_nhds_iff.mp (hfin.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨r, hr, h⟩ := exists_between (lt_min hR hb)
  obtain ⟨hr', hrb⟩ := lt_min_iff.mp h
  have hz : surface_critical S 0 r f₀ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact hsub (closedBall_subset_ball hrb hx.1.2)
      ⟨⟨hx.1.1, closedBall_subset_closedBall hr'.le hx.1.2⟩, hx.2⟩
  refine ⟨r, hr, hr', hz, ?_⟩
  intro t _ ht x hx hxt f hf
  by_contra! h
  have hcrit : x ∈ surface_critical S 0 r f₀ := by
    refine ⟨⟨hx, mem_closedBall.mpr (hxt.trans_le ht)⟩, f, hf, ?_⟩
    intro v hv
    let d := fun y : E3 => dist y 0
    let g := fun t : ℝ => t ^ 2 / 2
    have hg : DifferentiableAt ℝ g (d x) := by unfold g; fun_prop
    have hd : DifferentiableAt ℝ d x :=
      differentiableAt_id.dist ℝ (differentiableAt_const 0) (show x ≠ 0 from (hp.1 hx).2)
    have he : f₀ = g ∘ d := by ext; simp [d, g]
    rw [he, fderiv_comp x hg hd, ContinuousLinearMap.comp_apply, show fderiv ℝ d x v = 0 from h v hv,
      map_zero]
  exact (show x ∉ (∅ : Set E3) from notMem_empty _) (hz ▸ hcrit)

/-- §3. Below a common outer regular radius there are only finitely
many critical points in total. Every sufficiently small positive radius
is regular, with no critical points even on the closed inner window. -/
theorem white_radial_window (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ regular_radius S 0 d ∧
      (∀ x ∈ S ∩ closedBall (0 : E3) d, ∀ n φ, normal_chart S x n φ →
        (∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v) ∧
        Function.Injective (fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0)) ∧
      (∀ x ∈ surface_critical S 0 d f₀, ∀ᶠ y in 𝓝[S] x, y ≠ x → ‖x‖ < ‖y‖) ∧
      (surface_critical S 0 d f₀).Finite ∧
      ∃ r : ℝ, 0 < r ∧ r < d ∧ surface_critical S 0 r f₀ = ∅ ∧
        ∀ t : ℝ, 0 < t → t ≤ r → regular_radius S 0 t := by
  obtain ⟨d, hd, hd', hreg, hh, hmin, _⟩ := white_radial_minima hs hdec
  have hh' := fun x hx n φ h => (hh x hx n φ h).1
  have hfin := radial_finite hs hp hd hd' hh' hmin (white_finite_components hs hp hd hd' hh')
  exact ⟨d, hd, hd', hreg, hh, hmin, hfin, radial_regular hp hd hfin⟩

end RemovableSingularityLean.RemovalCriteria
