/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.AnnularCharts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar Sard theorem on two-dimensional charts

§3. For a pair of critical points the gradient vanishes at both
endpoints. A uniform affine approximation to the gradient therefore
bounds the gradient on the whole segment by an arbitrarily small
multiple of the length. The resulting quadratic oscillation estimate
is measured using two-dimensional Hausdorff measure.
-/

public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E}

/-- On a segment between critical points, the linear part of the
approximation to Df is itself small in the segment direction. -/
private theorem derivative_on_critical_segment
    {x y : E} {H : E →L[ℝ] E →L[ℝ] ℝ} {ε : ℝ≥0}
    (hH : ApproximatesLinearOn (fderiv ℝ f) H s (ε / 2))
    (hs : segment ℝ x y ⊆ s)
    (hx : fderiv ℝ f x = 0) (hy : fderiv ℝ f y = 0)
    (z : E) (hz : z ∈ segment ℝ x y) :
    ‖fderiv ℝ f z‖ ≤ ε * ‖y - x‖ := by
  have hx' := hs (left_mem_segment ℝ x y)
  have hy' := hs (right_mem_segment ℝ x y)
  have hb := hH y hy' x hx'
  rw [hx, hy, sub_zero, zero_sub, norm_neg] at hb
  have hc := hH z (hs hz) x hx'
  rw [hx, sub_zero] at hc
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hz
  rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht] at hc
  calc
    _ ≤ ‖t • H (y - x)‖ +
        ‖t • H (y - x) - fderiv ℝ f (x + t • (y - x))‖ := norm_le_insert _ _
    _ ≤ ‖H (y - x)‖ + ↑(ε / 2 : ℝ≥0) * ‖y - x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht, norm_sub_rev]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht')
        (hc.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (norm_nonneg _) ht') (NNReal.coe_nonneg _)))
    _ ≤ ↑(ε / 2 : ℝ≥0) * ‖y - x‖ + ↑(ε / 2 : ℝ≥0) * ‖y - x‖ :=
      add_le_add_left hb _
    _ = _ := by push_cast; ring

/-- An arbitrarily small quadratic Hölder constant on the critical set
near each C² point. The Hessian may have any rank. -/
theorem critical_holderOnWith (hf : ContDiffAt ℝ 2 f x) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ HolderOnWith ε 2 f (U ∩ {y | fderiv ℝ f y = 0}) := by
  have hg := hf.fderiv_right (m := 1) (by norm_num)
  have hD := hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  obtain ⟨t, ht, hH⟩ := hD.approximates_deriv_on_nhds (c := ε / 2)
    (.inr (half_pos hε))
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (hf.eventually (by norm_num)))
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_⟩
  intro y hy z hz
  have hs := ((convex_ball x r).segment_subset hz.1 hy.1).trans hrt
  have hd : ∀ w ∈ segment ℝ z y, DifferentiableAt ℝ f w :=
    fun w hw => (show ContDiffAt ℝ 2 f w from (hs hw).2).differentiableAt (by norm_num)
  have hb := (convex_segment z y).norm_image_sub_le_of_norm_fderiv_le hd
    (derivative_on_critical_segment hH (hs.trans inter_subset_left) hz.2 hy.2)
    (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
  rw [edist_dist, edist_dist, NNReal.coe_ofNat, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul ε.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rwa [dist_eq_norm, dist_eq_norm, sq, ← mul_assoc]

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem critical_image_le {B : Set E} (hB : MeasurableSet B) (hs : s ⊆ B)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x) (hz : ∀ x ∈ s, fderiv ℝ f x = 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    volume (f '' s) ≤ (ε : ℝ≥0∞) * μH[2] B := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  let : Nonempty s := h.to_subtype
  choose U ho hu hh using fun p : s => critical_holderOnWith (hf p p.property) hε
  obtain ⟨i, hi⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    U ho (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hu ⟨x, hx⟩⟩)
  let V := fun n => U (i n)
  let W := disjointed V
  have hw : s ⊆ ⋃ n, W n := by
    unfold W
    rw [iUnion_disjointed]
    exact hi
  have hm : ∀ n, MeasurableSet (W n) :=
    MeasurableSet.disjointed (f := V) (fun n => (ho (i n)).measurableSet)
  have he (n : ℕ) : volume (f '' (s ∩ W n)) ≤ (ε : ℝ≥0∞) * μH[2] (B ∩ W n) := by
    have hc : HolderOnWith ε 2 f (s ∩ W n) := (hh (i n)).mono fun x hx =>
      ⟨disjointed_subset V n hx.2, hz x hx.1⟩
    have hl := hc.hausdorffMeasure_image_le (by norm_num) (d := 1) zero_le_one
    rw [hausdorffMeasure_real, ENNReal.rpow_one, NNReal.coe_ofNat, mul_one] at hl
    exact hl.trans (mul_le_mul_right (measure_mono (inter_subset_inter_left _ hs)) _)
  calc
    volume (f '' s) ≤ volume (⋃ n, f '' (s ∩ W n)) := by
      rw [← image_iUnion, ← inter_iUnion, inter_eq_left.mpr hw]
    _ ≤ ∑' n, volume (f '' (s ∩ W n)) := measure_iUnion_le _
    _ ≤ ∑' n, (ε : ℝ≥0∞) * μH[2] (B ∩ W n) := tsum_le_tsum he
    _ = (ε : ℝ≥0∞) * μH[2] (⋃ n, B ∩ W n) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion]
      · exact pairwise_disjoint_mono (disjoint_disjointed V) fun n => inter_subset_right
      · exact fun n => hB.inter (hm n)
    _ ≤ _ := by
      rw [← inter_iUnion]
      exact mul_le_mul_right (measure_mono inter_subset_left) _

end Measure

variable [FiniteDimensional ℝ E]

/-- Scalar Sard theorem for a C² function on a two-dimensional chart.
There are no measurability assumptions on the set of critical points. -/
theorem critical_values_null (hd : Module.finrank ℝ E = 2)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x) (hz : ∀ x ∈ s, fderiv ℝ f x = 0) :
    volume (f '' s) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← iUnion_inter_closedBall_nat s 0, image_iUnion]
  apply measure_iUnion_null
  intro n
  let B := closedBall (0 : E) (n : ℝ)
  have hB : μH[2] B ≠ ∞ := by
    have hh : μH[(Module.finrank ℝ E : ℝ)] B < ∞ := measure_closedBall_lt_top
    simpa only [hd, Nat.cast_ofNat] using hh.ne
  have ht : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * μH[2] B) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * μH[2] B) (𝓝 0)
        (𝓝 (((0 : ℝ≥0) : ℝ≥0∞) * μH[2] B)) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.mpr tendsto_id) (.inr hB)
    rw [ENNReal.coe_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact critical_image_le measurableSet_closedBall inter_subset_right
    (fun p hp => hf p hp.1) (fun p hp => hz p hp.1) hε

/-- Almost every scalar level is regular at every preimage in the chart. -/
theorem ae_regular_value (hd : Module.finrank ℝ E = 2)
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x) :
    ∀ᵐ r : ℝ, ∀ x ∈ s, f x = r → fderiv ℝ f x ≠ 0 := by
  have h := critical_values_null (s := {x ∈ s | fderiv ℝ f x = 0}) hd
    (fun p hp => hf p hp.1) (fun _ hp => hp.2)
  rw [ae_iff]
  apply measure_mono_null _ h
  intro r hr
  by_contra hn
  exact hr fun x hx he hz => hn ⟨x, ⟨hx, hz⟩, he⟩

section Surface

variable {S : Set E3} {p : E3}

/-- Surface charts obtained by completing the defining differential.
Every nearby surface point has a C² parametrization through it that stays
in the surface. The same parametrization works on a whole neighborhood. -/
theorem local_surface_parametrization (hs : embedded_surface S) {x : E3} (hx : x ∈ S) :
    ∃ (U : Set E3) (φ : ℝ × ℝ → E3), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ S ∩ U, ∃ a, φ a = y ∧ ContDiffAt ℝ 2 φ a ∧
        ∀ᶠ b in 𝓝 a, φ b ∈ S := by
  obtain ⟨f, hf⟩ := hs x hx
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  obtain ⟨hd, hn⟩ := strict_surface_equation hf
  have hsurj : Function.Surjective (fderiv ℝ f x) := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f x v ≠ 0 := by
      by_contra! h
      exact hn (ContinuousLinearMap.ext h)
    exact fun r => ⟨(r / fderiv ℝ f x v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ × ℝ) hsurj (by simp [E3, Module.finrank_prod])
  let F : E3 → ℝ × ℝ × ℝ := fun y => (f y, Q y)
  let A := (LinearEquiv.ofBijective ((fderiv ℝ f x).prod Q).toLinearMap hQ).toContinuousLinearEquiv
  have hF : ContDiffAt ℝ 2 F x := hc.prodMk Q.contDiff.contDiffAt
  have hA : HasFDerivAt F (A : E3 →L[ℝ] ℝ × ℝ × ℝ) x :=
    hd.hasFDerivAt.prodMk Q.hasFDerivAt
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hstrict := hF.hasStrictFDerivAt hA h2
  let G := hF.localInverse hA h2
  let φ : ℝ × ℝ → E3 := fun a => G (0, a)
  have he : F x = (0, Q x) := Prod.ext (hf.2.2.self_of_nhds.mp hx) rfl
  have hg : ContDiffAt ℝ 2 G (0, Q x) := he ▸ hF.to_localInverse hA h2
  have hφ : ContDiffAt ℝ 2 φ (Q x) :=
    hg.comp (Q x) (f := Prod.mk 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hφx : φ (Q x) = x := by
    unfold φ
    rw [← he]
    exact hF.localInverse_apply_image hA h2
  have hright : ∀ᶠ z in 𝓝 (0, Q x), F (G z) = z := he ▸ hstrict.eventually_right_inverse
  have hmem : ∀ᶠ a in 𝓝 (Q x), φ a ∈ S := by
    have ht := hφ.continuousAt.tendsto
    rw [hφx] at ht
    filter_upwards [ht.eventually hf.2.2,
      (continuous_const.prodMk continuous_id |>.tendsto (Q x)).eventually hright] with a ha ha'
    exact ha.mpr (congrArg Prod.fst ha')
  have hlocal : ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q y) = y ∧ ContDiffAt ℝ 2 φ (Q y) ∧
      ∀ᶠ b in 𝓝 (Q y), φ b ∈ S := by
    filter_upwards [hf.2.2, hstrict.eventually_left_inverse,
      Q.continuous.continuousAt.eventually (hφ.eventually (by norm_num)),
      Q.continuous.continuousAt.eventually (eventually_eventually_nhds.mpr hmem)]
      with y hy hy' hyc hym hs'
    refine ⟨?_, hyc, hym⟩
    change G (f y, Q y) = y at hy'
    rw [hy.mp hs'] at hy'
    exact hy'
  obtain ⟨U, hU, ho, hxU⟩ := _root_.mem_nhds_iff.mp hlocal
  exact ⟨U, φ, ho, hxU, fun y hy => ⟨Q y, hU hy.2 hy.1⟩⟩

private theorem regular_from_parametrization {φ : ℝ × ℝ → E3} {a : ℝ × ℝ}
    {f g : E3 → ℝ} (hf : defines_surface_at 2 f S (φ a))
    (hφ : ContDiffAt ℝ 2 φ a) (hm : ∀ᶠ b in 𝓝 a, φ b ∈ S)
    (hg : ContDiffAt ℝ 2 g (φ a)) (hr : fderiv ℝ (g ∘ φ) a ≠ 0) :
    ∃ v, fderiv ℝ f (φ a) v = 0 ∧ fderiv ℝ g (φ a) v ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (g ∘ φ) a w ≠ 0 := by
    by_contra! h
    exact hr (ContinuousLinearMap.ext h)
  have he : f ∘ φ =ᶠ[𝓝 a] fun _ => 0 :=
    (hm.and (hφ.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1
  have hd := hφ.differentiableAt (by norm_num)
  have h := ((strict_surface_equation hf).1.hasFDerivAt.comp a hd.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq he)
  rw [fderiv_comp _ (hg.differentiableAt (by norm_num)) hd, ContinuousLinearMap.comp_apply] at hw
  exact ⟨fderiv ℝ φ a w, DFunLike.congr_fun h w, hw⟩

/-- Almost every level is regular at every C² point of the ambient
function along an embedded surface. This holds simultaneously for
all local defining functions, by differentiating each on the same chart. -/
theorem ae_regular_on_surface (hs : embedded_surface S) (g : E3 → ℝ) :
    ∀ᵐ r : ℝ, ∀ x ∈ S, g x = r → ContDiffAt ℝ 2 g x →
      ∀ f, defines_surface_at 2 f S x →
        ∃ v, fderiv ℝ f x v = 0 ∧ fderiv ℝ g x v ≠ 0 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  let : Nonempty S := h.to_subtype
  choose U φ ho hx hφ using fun x : S => local_surface_parametrization hs x.property
  obtain ⟨i, hi⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U ho (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩)
  have hall : ∀ᵐ r : ℝ, ∀ n : ℕ, ∀ a : ℝ × ℝ,
      ContDiffAt ℝ 2 (g ∘ φ (i n)) a → (g ∘ φ (i n)) a = r →
        fderiv ℝ (g ∘ φ (i n)) a ≠ 0 := by
    apply ae_all_iff.mpr
    intro n
    exact ae_regular_value (s := {a | ContDiffAt ℝ 2 (g ∘ φ (i n)) a})
      (f := g ∘ φ (i n)) (by simp [Module.finrank_prod]) (fun _ ha => ha)
  filter_upwards [hall] with r hr y hy hyr hg f hf
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hi hy)
  obtain ⟨a, rfl, hc, hm⟩ := hφ (i n) y ⟨hy, hn⟩
  exact regular_from_parametrization hf hc hm hg (hr n a (hg.comp a hc) hyr)

/-- §3. The center stays fixed. The surface need not be compact
or connected. The radius zero, where distance fails to be smooth,
is excluded as a single null value. -/
theorem ae_regular_radius (hs : embedded_surface S) (p : E3) :
    ∀ᵐ r : ℝ, regular_radius S p r := by
  have hn : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_regular_on_surface hs (fun y => dist y p), hn] with r hr hne
  intro x hx he
  have hxp : x ≠ p := fun h => hne (he.symm.trans (dist_eq_zero.mpr h))
  exact hr x hx he (contDiffAt_id.dist ℝ contDiffAt_const hxp)

/-- Choose a transverse sphere in any prescribed nonempty interval. -/
theorem exists_regular_radius_between (hs : embedded_surface S) (p : E3)
    {a b : ℝ} (hab : a < b) : ∃ r : ℝ, a < r ∧ r < b ∧ regular_radius S p r := by
  by_contra hn
  have hz : volume (Ioo a b) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (ae_regular_radius hs p))
    exact fun r hr h => hn ⟨r, hr.1, hr.2, h⟩
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

/-- The inner radii for the annular subsurface exhaustion are available
for every regular outer radius on the same punctured surface. -/
theorem subsurface_exhaustion_of_regular_radius {ρ R : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (ball p ρ \ {p}))
    (hR : 0 < R) (hρ : R < ρ) (ho : regular_radius S p R) :
    ∀ K ⊆ S ∩ closedBall p R, IsCompact K → IsConnected K →
      ∃ C, compact_subsurface C (S ∩ closedBall p R) ∧ K ⊆ C :=
  subsurface_exhaustion_of_regular_radii hs hp hR hρ ho
    (fun _ hε => exists_regular_radius_between hs p hε)

/-- Choose the outer radius inside both the properness window and an
arbitrary prescribed scale. All inner cuts keep the same center p. -/
theorem exists_regular_annular_exhaustion {ρ ε : ℝ} (hs : embedded_surface S)
    (hp : proper_in S (ball p ρ \ {p})) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ R < ρ ∧ R < ε ∧ regular_radius S p R ∧
      ∀ K ⊆ S ∩ closedBall p R, IsCompact K → IsConnected K →
        ∃ C, compact_subsurface C (S ∩ closedBall p R) ∧ K ⊆ C := by
  obtain ⟨R, hR, h, hr⟩ := exists_regular_radius_between hs p (lt_min hρ hε)
  obtain ⟨hr₁, hr₂⟩ := lt_min_iff.mp h
  exact ⟨R, hR, hr₁, hr₂, hr, subsurface_exhaustion_of_regular_radius hs hp hR hr₁ hr⟩

end Surface

end RemovableSingularityLean.FiniteGenus
