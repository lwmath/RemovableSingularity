/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.AreaFormula
public import RemovableSingularityLean.FiniteGenus.Curvature
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Integrating the tangency count

§3. The formulas use a single target chart with its spherical
area weight. Source chart domains can be cut into countably many disjoint
pieces, without a bound on the number of ends or components.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Function

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {ι X : Type*} [Countable ι] [MeasurableSpace X] [MeasurableSingletonClass X]
  {u : ι → Set E} {p : ι → E → X} {F : ι → E → E} {w : E → ℝ≥0∞}

/-- §3. Bound the total absolute Jacobian of the direction maps
using the count of saddles on the original surface. A single sign in each
source chart suffices, so a global normal is unnecessary. -/
theorem integrated_saddle_bound (hu : ∀ i, MeasurableSet (u i))
    (hi : ∀ i, InjOn (p i) (u i)) (hd : Pairwise (Disjoint on fun i => p i '' u i))
    (hF : ∀ i, ∀ x ∈ u i, DifferentiableAt ℝ (F i) x) (hw : Measurable w)
    (g₀ : ℕ) (b : E → ℕ) (saddles : E → Set X)
    (hs : ∀ᵐ y ∂μ, ∀ i, ∀ x ∈ u i, F i x = y → p i x ∈ saddles y)
    (hc : ∀ᵐ y ∂μ, (saddles y).Finite ∧ (saddles y).ncard ≤ 6 * g₀ + 6 * b y) :
    (∑' i, ∫⁻ x in u i, ENNReal.ofReal |(fderiv ℝ (F i) x).det| * w (F i x) ∂μ) ≤
      (6 * g₀ : ℝ≥0∞) * (∫⁻ y, w y ∂μ) + 6 * ∫⁻ y, (b y : ℝ≥0∞) * w y ∂μ := by
  rw [(area_formula_charts μ hu hi hd hF hw).2,
    ← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' 6 _ (by finiteness),
    ← lintegral_add_left (f := fun y => (6 * g₀ : ℝ≥0∞) * w y) (measurable_const.mul hw)]
  apply lintegral_mono_ae
  filter_upwards [hs, hc] with y hy hcy
  have hsub : (⋃ i, p i '' (u i ∩ F i ⁻¹' {y})) ⊆ saddles y := by
    intro z hz
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
    exact hy i x hx.1 hx.2
  rw [← mul_assoc 6 (b y : ℝ≥0∞), ← add_mul]
  refine mul_le_mul_of_nonneg_right ((measure_mono hsub).trans ?_) zero_le
  rw [Measure.count_apply_finite _ hcy.1, ← ncard_eq_toFinset_card _ hcy.1]
  exact_mod_cast hcy.2

/-- In a compact source chart a C¹ direction map has finite integrated
multiplicity. The exceptional infinite fibers have measure zero. -/
theorem compact_fiber_count {K : Set E} {f : E → E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    AEMeasurable (fun y => Measure.count (K ∩ f ⁻¹' {y})) μ ∧
    (∫⁻ y, Measure.count (K ∩ f ⁻¹' {y}) ∂μ) < ∞ ∧
    ∀ᵐ y ∂μ, (K ∩ f ⁻¹' {y}).Finite := by
  obtain ⟨hm, he⟩ := area_formula_count μ hK.measurableSet
    (fun x hx => (hf x hx).differentiableAt one_ne_zero)
    (w := fun _ => 1) measurable_const
  simp only [mul_one] at hm he
  have hc : ContinuousOn (fun x => |(fderiv ℝ f x).det|) K := by
    intro x hx
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hf x hx).continuousAt_fderiv one_ne_zero)).abs.continuousWithinAt
  have hfin : (∫⁻ y, Measure.count (K ∩ f ⁻¹' {y}) ∂μ) < ∞ := by
    rw [← he]
    obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hc).bddAbove
    exact setLIntegral_lt_top_of_le_nnreal hK.measure_lt_top.ne
      ⟨C.toNNReal, fun x hx => ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hx))⟩
  refine ⟨hm, hfin, ?_⟩
  filter_upwards [ae_lt_top' hm hfin.ne] with y hy
  exact Measure.count_apply_lt_top.mp hy

/-- §3. It suffices to cover all boundary critical points by the
images of fibers in finitely many compact charts of the unit normal bundle.
Overlaps and multiple parametrizations in this cover are harmless. -/
theorem boundary_count_integrable {κ : Type*} [Fintype κ]
    {K : κ → Set E} {Q : κ → E → E} (q : κ → E → X) (critical : E → Set X)
    (hK : ∀ i, IsCompact (K i)) (hQ : ∀ i, ∀ x ∈ K i, ContDiffAt ℝ 1 (Q i) x)
    (hcover : ∀ᵐ y ∂μ, critical y ⊆ ⋃ i, q i '' (K i ∩ Q i ⁻¹' {y}))
    {M : ℝ≥0} (hw : ∀ y, w y ≤ M) :
    (∀ᵐ y ∂μ, (critical y).Finite) ∧
    (∫⁻ y, ((critical y).ncard : ℝ≥0∞) * w y ∂μ) < ∞ := by
  have h (i : κ) := compact_fiber_count μ (hK i) (hQ i)
  have hall := ae_all_iff.mpr (fun i => (h i).2.2)
  have hfin : ∀ᵐ y ∂μ, (critical y).Finite := by
    filter_upwards [hall, hcover] with y hy hc
    exact (finite_iUnion (fun i => (hy i).image (q i))).subset hc
  refine ⟨hfin, ?_⟩
  have hsum : (∫⁻ y, ∑' i, Measure.count (K i ∩ Q i ⁻¹' {y}) ∂μ) < ∞ := by
    rw [lintegral_tsum (fun i => (h i).1), tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => (h i).2.1
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top hsum (ENNReal.coe_lt_top (r := M)))
  rw [← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hall, hcover, hfin] with y hy hc hcy
  refine mul_le_mul' ?_ (hw y)
  rw [ncard_eq_toFinset_card _ hcy, ← Measure.count_apply_finite _ hcy]
  refine (measure_mono hc).trans ((measure_iUnion_le _).trans (tsum_le_tsum ?_))
  intro i
  dsimp only
  rw [Measure.count_apply_finite _ ((hy i).image (q i)), Measure.count_apply_finite _ (hy i),
    ← ncard_eq_toFinset_card _ ((hy i).image (q i)), ← ncard_eq_toFinset_card _ (hy i)]
  exact Nat.cast_le.mpr (ncard_image_le (hy i))

omit [Measure.IsAddHaarMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Countable ι] in
private theorem integrate_jacobian_lower_bound {a : ι → E → ℝ≥0∞}
    {k J : ι → E → ℝ} {c C : ℝ}
    (hu : ∀ i, MeasurableSet (u i))
    (ha : ∀ i, AEMeasurable (a i) (μ.restrict (u i)))
    (harea : (∑' i, ∫⁻ x in u i, a i x ∂μ) < ∞) (hc : 0 < c)
    (hjac : ∀ i, ∀ x ∈ u i, c * k i x - C ≤ J i x)
    (hJ : (∑' i, ∫⁻ x in u i, ENNReal.ofReal (J i x) * a i x ∂μ) < ∞) :
    (∑' i, ∫⁻ x in u i, ENNReal.ofReal (k i x) * a i x ∂μ) < ∞ := by
  have hb (i : ι) :
      ENNReal.ofReal c * (∫⁻ x in u i, ENNReal.ofReal (k i x) * a i x ∂μ) ≤
        (∫⁻ x in u i, ENNReal.ofReal (J i x) * a i x ∂μ) +
          ENNReal.ofReal C * ∫⁻ x in u i, a i x ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right' _ (g := fun x => ENNReal.ofReal C * a i x)
        (aemeasurable_const.mul (ha i))]
    refine setLIntegral_mono' (hu i) fun x hx => ?_
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_of_nonneg_right
      ((ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (hjac i x hx))).trans
        ENNReal.ofReal_add_le) zero_le
  have h := tsum_le_tsum hb
  rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left] at h
  have ht := h.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hJ, ENNReal.mul_lt_top ENNReal.ofReal_lt_top harea⟩)
  rcases ENNReal.mul_lt_top_iff.mp ht with hh | hh | hh
  · exact hh.2
  · exact ((ENNReal.ofReal_pos.mpr hc).ne' hh).elim
  · exact hh.trans_lt ENNReal.zero_lt_top

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- §3 in principal frames. Here a is the surface area density in the
source coordinates, w the area density of the target chart, and hcoord changes
from the two chart bases to orthonormal frames. The frame estimates need only
hold on the pieces, with the same constants on every piece. -/
theorem finite_total_curvature_in_charts
    (hu : ∀ i, MeasurableSet (u i)) (hi : ∀ i, InjOn (p i) (u i))
    (hd : Pairwise (Disjoint on fun i => p i '' u i))
    (hF : ∀ i, ∀ x ∈ u i, DifferentiableAt ℝ (F i) x) (hw : Measurable w)
    (hwfin : (∫⁻ y, w y ∂μ) < ∞)
    (g₀ : ℕ) (b : E → ℕ) (saddles : E → Set X)
    (hs : ∀ᵐ y ∂μ, ∀ i, ∀ x ∈ u i, F i x = y → p i x ∈ saddles y)
    (hc : ∀ᵐ y ∂μ, (saddles y).Finite ∧ (saddles y).ncard ≤ 6 * g₀ + 6 * b y)
    (hb : (∫⁻ y, (b y : ℝ≥0∞) * w y ∂μ) < ∞)
    {a : ι → E → ℝ≥0∞} (ha : ∀ i, AEMeasurable (a i) (μ.restrict (u i)))
    (harea : (∑' i, ∫⁻ x in u i, a i x ∂μ) < ∞)
    (A B C : ι → E → Mat₂) {m M H δ L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hδ : 0 < δ)
    (hcoord : ∀ i, ∀ x ∈ u i,
      ENNReal.ofReal |(B i x + C i x * A i x).det| * a i x =
        ENNReal.ofReal |(fderiv ℝ (F i) x).det| * w (F i x))
    (hframe : ∀ i, ∀ x ∈ u i, ∃ (P : Mat₂) (H₀ : ℝ),
      A i x 0 1 = 0 ∧ A i x 1 0 = 0 ∧
      m ≤ P 0 0 ∧ P 0 0 ≤ M ∧ m ≤ P 1 1 ∧ P 1 1 ≤ M ∧
      P 0 0 * A i x 0 0 + P 1 1 * A i x 1 1 = -H₀ ∧ |H₀| ≤ H ∧
      δ ≤ |(C i x).det| ∧ (∑ r, ∑ s, ((C i x)⁻¹ * B i x) r s ^ 2) ≤ L) :
    (∑' i, ∫⁻ x in u i, ENNReal.ofReal (∑ r, ∑ s, A i x r s ^ 2) * a i x ∂μ) < ∞ := by
  let c := m / (2 * M)
  have hcpos : 0 < c := div_pos hm (mul_pos two_pos hM)
  refine integrate_jacobian_lower_bound μ
    (J := fun i x => |(B i x + C i x * A i x).det|)
    (C := δ * (H ^ 2 / (2 * m ^ 2) + (1 / 2 + 1 / (2 * c)) * L))
    hu ha harea (half_pos (mul_pos hδ hcpos)) ?_ ?_
  · intro i x hx
    obtain ⟨P, H₀, h01, h10, hp, hp', hq, hq', htr, hH, hc', hl⟩ := hframe i x hx
    exact jacobian_lower_bound_of_stationarity (A i x) P (B i x) (C i x)
      h01 h10 hm hp hp' hq hq' htr hH hδ hc' hl
  · have hJ := integrated_saddle_bound μ hu hi hd hF hw g₀ b saddles hs hc
    exact lt_of_eq_of_lt (tsum_congr fun i => setLIntegral_congr_fun (hu i) (hcoord i))
      (hJ.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness) hwfin,
        ENNReal.mul_lt_top (by finiteness) hb⟩))

end RemovableSingularityLean.FiniteGenus
