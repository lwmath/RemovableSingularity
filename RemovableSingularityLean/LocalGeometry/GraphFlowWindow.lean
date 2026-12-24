/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphSmoothFrames
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Compact sets for the two-sided flow comparison

§2. Leave room both for applying the smooth flows at new
initial points and for moving the original initial data during the
comparison. A uniform speed bound controls the latter displacement.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


open Metric

/-- Two nested compact neighborhoods inside the phase space of the chart. -/
theorem exists_graph_flow_sets {S : Set (E × E)} {U : Set E} (hs : IsCompact S)
    (ho : IsOpen U) (hm : MapsTo Prod.fst S U) :
    ∃ B M : Set (E × E), IsCompact B ∧ IsCompact M ∧ S ⊆ interior B ∧
      B ⊆ interior M ∧ MapsTo Prod.fst M U := by
  obtain ⟨M, hM, hSM, hm'⟩ := exists_compact_between hs (ho.preimage continuous_fst) hm
  obtain ⟨B, hB, hSB, hBM⟩ := exists_compact_between hs isOpen_interior hSM
  exact ⟨B, M, hB, hM, hSB, hBM, hm'⟩

/-- Inside the compact comparison set, retain a common open set of initial
data and a positive time radius for all paths of speed at most C. -/
theorem exists_graph_flow_window {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] {S B : Set F} {T C : ℝ} (hs : IsCompact S)
    (hsB : S ⊆ interior B) (hT : 0 < T) (hC : 1 ≤ C) :
    ∃ (W : Set F) (R : ℝ), IsOpen W ∧ S ⊆ W ∧ W ⊆ B ∧ 0 < R ∧ R < T ∧
      ∀ (z v : ℝ → F), z 0 ∈ W →
        (∀ t ∈ Icc (-T) T, HasDerivWithinAt z (v t) (Icc (-T) T) t) →
        (∀ t ∈ Icc (-T) T, ‖v t‖ ≤ C) → MapsTo z (Icc (-R) R) B := by
  obtain ⟨D, hD, hSD, hDB⟩ := exists_compact_between hs isOpen_interior hsB
  obtain ⟨δ, hδ, hinc⟩ := hD.exists_cthickening_subset_open isOpen_interior hDB
  have hc := zero_lt_one.trans_le hC
  let R := min (T / 2) (δ / C)
  have hR : 0 < R := lt_min (half_pos hT) (div_pos hδ hc)
  have hr : R < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
  refine ⟨interior D, R, isOpen_interior, hSD, interior_subset.trans (hDB.trans interior_subset),
    hR, hr, ?_⟩
  intro z v hx hz hv t ht
  have ht' := (Icc_subset_Icc (neg_le_neg hr.le) hr.le) ht
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hz hv h0 ht'
  have hd : dist (z t) (z 0) ≤ δ := by
    rw [dist_eq_norm]
    rw [sub_zero, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ((abs_le.mpr ht).trans (min_le_right _ _))
      hc.le).trans_eq (mul_div_cancel₀ _ hc.ne'))
  exact interior_subset (hinc (mem_cthickening_of_dist_le _ _ _ _ (interior_subset hx) hd))

variable {T R : ℝ}

theorem IsGraphParallel.restrict {u : E → ℝ} {z : ℝ → E × E} {P : ℝ → E →L[ℝ] E}
    (h : IsGraphParallel u z P T) (hr : R ≤ T) : IsGraphParallel u z P R :=
  ⟨h.1, fun t ht => h.2 t (Icc_subset_Icc (neg_le_neg hr) hr ht)⟩

theorem IsGraphJacobi.restrict {u : E → ℝ} {z : ℝ → E × E} {P : ℝ → E →L[ℝ] E}
    {Z : ℝ → E × E →L[ℝ] E × E} (h : IsGraphJacobi u z P Z T)
    (hr : R ≤ T) : IsGraphJacobi u z P Z R :=
  ⟨h.1, fun w t ht => h.2.1 w t (Icc_subset_Icc (neg_le_neg hr) hr ht),
    fun w t ht => h.2.2 w t (Icc_subset_Icc (neg_le_neg hr) hr ht)⟩

end RemovableSingularityLean.LocalGeometry
