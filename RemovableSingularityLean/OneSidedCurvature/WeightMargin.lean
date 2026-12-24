/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightIteration
public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Successive margins in the weighted interior estimate

§4. Thicken the original compact set to open
neighborhoods with closures inside one fixed compact subset. The sum of
the tilt and defect densities is bounded there for each fixed surface and
height shift. This bound drops out of the estimate after iteration.
The surface can be proper in a larger ambient open set Ω.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

variable {S U K : Set E3} {C A B θ : ℝ}

/-- The outer integral is finite by properness, even if the whole
working surface has infinite area. -/
theorem weight_compact_finite (hs : embedded_surface S) (hp : proper_in S U)
    (hk : IsCompact K) (hku : K ⊆ U) {J : E3 → ℝ}
    (hc : ∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ L : ℝ, ∀ y ∈ Z, J y ≤ L) :
    (∫⁻ y in S ∩ K, E (J y) ∂μ) < ⊤ := by
  have hsk := hp.isCompact_inter hk hku
  have hm : μ (S ∩ K) < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hsk inter_subset_left
    intro x hx
    obtain ⟨f,hf⟩ := hs x hx
    exact ⟨f,hf.1.of_le (by norm_num),hf.2⟩
  obtain ⟨L,hL⟩ := hc _ hsk inter_subset_left
  have hle (y) (hy : y ∈ S ∩ K) : E (J y) ≤ E L :=
    ENNReal.ofReal_le_ofReal (hL y hy)
  refine (setLIntegral_mono measurable_const hle).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm

/-- R is the first available margin. Each of the two inequalities is
used with the same margin and there is room for the closed thickening
on each half. The next available margin is R/2. -/
theorem weight_margin_iteration_width (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : (1 + C) * θ ≤ 1 / 16) {t : ℝ} (ht : 0 < t) :
    let R := min (t / 16) 1
    R ∈ Ioc (0 : ℝ) 1 ∧ ∀ {K U : Set E3}, IsCompact K → cthickening t K ⊆ U →
      cthickening (16 * R) K ⊆ U ∧
      ∀ {S Ω : Set E3} {I J T : E3 → ℝ} {M : ℝ≥0∞},
      embedded_surface S → proper_in S Ω → U ⊆ Ω →
      (∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ L : ℝ, ∀ y ∈ Z, J y ≤ L) →
      (∀ y ∈ S, I y ≤ J y) →
      (∀ {V W : Set E3} {r : ℝ}, IsOpen V → IsOpen W →
        IsCompact (closure V) → IsCompact (closure W) → closure W ⊆ U →
        r ∈ Ioc (0 : ℝ) 1 → cthickening r V ⊆ W →
        (∫⁻ y in S ∩ V, E (J y) ∂μ) ≤
          E C * (∫⁻ y in S ∩ W, E (T y) ∂μ) +
          E θ * (∫⁻ y in S ∩ W, E (I y) ∂μ) + E (A / r ^ 3) * M ∧
        (∫⁻ y in S ∩ V, E (T y) ∂μ) ≤
          E θ * (∫⁻ y in S ∩ W, E (J y) ∂μ) + E (B / r ^ 3) * M) →
      (∫⁻ y in S ∩ K, E (J y) ∂μ) ≤ E (2 * (C * B + A) / R ^ 3) * M := by
  intro R
  have hR : R ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by positivity) zero_lt_one,min_le_right _ _⟩
  refine ⟨hR,?_⟩
  intro K U hk htU
  let L := cthickening (16 * R) K
  have hLU : L ⊆ U := (cthickening_mono
    (by linarith only [show R ≤ t / 16 from min_le_left _ _] : 16 * R ≤ t) K).trans htU
  have hL : IsCompact L := hk.cthickening
  refine ⟨hLU,?_⟩
  intro S Ω I J T M hs hp hu hc hI hest
  let V := fun r => thickening (16 * R - 8 * r) K
  let F := fun r => ∫⁻ y in S ∩ V r, E (J y) ∂μ
  have hv (r : ℝ) (hr : 0 < r) : closure (V r) ⊆ L :=
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith only [hr]) K)
  have hvk (r : ℝ) (hr : 0 < r) : IsCompact (closure (V r)) :=
    hL.of_isClosed_subset isClosed_closure (hv r hr)
  have hbound (r) (hr : r ∈ Ioc 0 R) : F r ≤ ∫⁻ y in S ∩ L, E (J y) ∂μ :=
    lintegral_mono_set (inter_subset_inter (Subset.refl _) (subset_closure.trans (hv r hr.1)))
  have hkv : K ⊆ V R := self_subset_thickening (by linarith only [hR.1]) K
  refine (lintegral_mono_set (inter_subset_inter (Subset.refl S) hkv)).trans
    (weight_halving (F := F) hR.1 (by positivity)
      (weight_compact_finite hs hp hL (hLU.trans hu) hc).ne hbound ?_)
  intro r hr
  have hr' : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1,hr.2.trans hR.2⟩
  have hm : 0 < 3 * r / 4 := by linarith only [hr.1]
  have hn := half_pos hr.1
  have h₁ : cthickening r (V r) ⊆ V (3 * r / 4) :=
    (cthickening_thickening_subset hr.1.le _ K).trans
      (cthickening_subset_thickening' (by linarith only [hr.1,hr.2]) (by linarith only [hr.1]) K)
  have h₂ : cthickening r (V (3 * r / 4)) ⊆ V (r / 2) :=
    (cthickening_thickening_subset hr.1.le _ K).trans
      (cthickening_subset_thickening' (by linarith only [hr.1,hr.2]) (by linarith only [hr.1]) K)
  have hdir := (hest isOpen_thickening isOpen_thickening (hvk r hr.1) (hvk _ hm)
    ((hv _ hm).trans hLU) hr' h₁).1
  have hrev := (hest isOpen_thickening isOpen_thickening (hvk _ hm) (hvk _ hn)
    ((hv _ hn).trans hLU) hr' h₂).2
  refine weight_contract hC hA hB hr.1 hsmall hdir hrev ?_
  have hsub : V (3 * r / 4) ⊆ V (r / 2) :=
    (subset_closure.trans (closure_subset_cthickening _ _)).trans h₂
  refine (lintegral_mono_set (inter_subset_inter (Subset.refl S) hsub)).trans ?_
  exact setLIntegral_mono' ((measurableSet_gap_surface hs).inter isOpen_thickening.measurableSet)
    fun y hy => ENNReal.ofReal_le_ofReal (hI y hy.1)
/-- A compact subset of an open set admits a positive initial margin. -/
theorem weight_margin_iteration (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : (1 + C) * θ ≤ 1 / 16) (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U) :
    ∃ R ∈ Ioc (0 : ℝ) 1, cthickening (16 * R) K ⊆ U ∧
      ∀ {S Ω : Set E3} {I J T : E3 → ℝ} {M : ℝ≥0∞},
      embedded_surface S → proper_in S Ω → U ⊆ Ω →
      (∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ L : ℝ, ∀ y ∈ Z, J y ≤ L) →
      (∀ y ∈ S, I y ≤ J y) →
      (∀ {V W : Set E3} {r : ℝ}, IsOpen V → IsOpen W →
        IsCompact (closure V) → IsCompact (closure W) → closure W ⊆ U →
        r ∈ Ioc (0 : ℝ) 1 → cthickening r V ⊆ W →
        (∫⁻ y in S ∩ V, E (J y) ∂μ) ≤
          E C * (∫⁻ y in S ∩ W, E (T y) ∂μ) +
          E θ * (∫⁻ y in S ∩ W, E (I y) ∂μ) + E (A / r ^ 3) * M ∧
        (∫⁻ y in S ∩ V, E (T y) ∂μ) ≤
          E θ * (∫⁻ y in S ∩ W, E (J y) ∂μ) + E (B / r ^ 3) * M) →
      (∫⁻ y in S ∩ K, E (J y) ∂μ) ≤ E (2 * (C * B + A) / R ^ 3) * M := by
  obtain ⟨t,ht,htU⟩ := hk.exists_cthickening_subset_open ho hku
  obtain ⟨hR,h⟩ := weight_margin_iteration_width hC hA hB hsmall ht
  exact ⟨min (t / 16) 1,hR,h hk htU⟩

end RemovableSingularityLean.OneSidedCurvature
