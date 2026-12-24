/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaBase
public import RemovableSingularityLean.Foundations.Extension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature selection in the shrinking annuli

§3. Maximize the product of the geometric curvature and the
distance to the two boundary spheres. Keep the original coordinates,
with the reciprocal curvature as the unit of length at the selected point.
Finite total curvature makes the curvature integral arbitrarily small
on these same windows.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory FiniteGenus LocalGeometry
open scoped ENNReal RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {S : Set E} {x y p : E} {ε r R ρ : ℝ} {μ : Measure E}

local notation "κ" => gapBaseCurvature S

/-- The window corresponding to the annulus with radii 1/2 and 2 in
units of the distance of the original point from zero. -/
@[expose] noncomputable def whiteAnnulus (r : ℝ) : Set E :=
  closedBall (0 : E) (2 * r) \ ball 0 (r / 2)

private noncomputable def annulus_depth (r : ℝ) (x : E) :=
  min (‖x‖ - r / 2) (2 * r - ‖x‖)

theorem whiteAnnulus_mem_iff :
    x ∈ whiteAnnulus r ↔ r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r := by
  simp only [whiteAnnulus, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt,
    and_comm]

theorem whiteAnnulus_subset (hr : 0 < r) (hr' : 2 * r < ρ) :
    whiteAnnulus r ⊆ ball (0 : E) ρ \ {0} := by
  intro z hz
  obtain ⟨hl, hu⟩ := whiteAnnulus_mem_iff.mp hz
  exact ⟨mem_ball_zero_iff.mpr (hu.trans_lt hr'),
    (norm_pos_iff.mp ((half_pos hr).trans_le hl))⟩

private theorem depth_le_norm (hr : 0 < r) (x : E) :
    annulus_depth r x ≤ ‖x‖ - r / 2 ∧ annulus_depth r x ≤ 2 * r - ‖x‖ ∧
      annulus_depth r x ≤ r := by
  have ha : annulus_depth r x ≤ ‖x‖ - r / 2 := min_le_left _ _
  have hb : annulus_depth r x ≤ 2 * r - ‖x‖ := min_le_right _ _
  exact ⟨ha, hb, by linarith⟩

private theorem depth_half_ball (hr : 0 < r) (hp : 0 < annulus_depth r p)
    (hy : y ∈ closedBall p (annulus_depth r p / 2)) :
    y ∈ whiteAnnulus r ∧ annulus_depth r p / 2 ≤ annulus_depth r y := by
  obtain ⟨hl, hu, _⟩ := depth_le_norm hr p
  have hd := mem_closedBall.mp hy
  have hd' := norm_sub_norm_le y p
  have hd'' := norm_sub_norm_le p y
  rw [← dist_eq_norm] at hd' hd''
  rw [dist_comm p y] at hd''
  exact ⟨whiteAnnulus_mem_iff.mpr ⟨by linarith, by linarith⟩,
    le_min (by linarith) (by linarith)⟩

theorem gapBaseCurvature_nonneg (S : Set E) (x : E) :
    0 ≤ gapBaseCurvature S x := Real.sqrt_nonneg _

theorem continuousOn_gapBaseCurvature (hs : embedded_surface S) : ContinuousOn κ S := by
  have hc := (squared_curvature_on_gapBaseCurvature hs (Subset.refl S)).continuousOn hs
  exact hc.sqrt.congr fun x _ => (Real.sqrt_sq (gapBaseCurvature_nonneg S x)).symm

private theorem exists_curvature_maximizer (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E) ρ \ {0})) (hx : x ∈ S)
    (hr : ‖x‖ = r) (hr' : 2 * r < ρ)
    (hk : ε ≤ r * κ x) :
    ∃ p ∈ S ∩ whiteAnnulus r, ε / 2 ≤ annulus_depth r p * κ p ∧
      ∀ y ∈ S ∩ whiteAnnulus r, annulus_depth r y * κ y ≤ annulus_depth r p * κ p := by
  have hpos : 0 < r := hr ▸ norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
  have hc : IsCompact (S ∩ whiteAnnulus r) := hp.isCompact_inter_annulus (half_pos hpos) hr'
  have hm : x ∈ S ∩ whiteAnnulus r :=
    ⟨hx, whiteAnnulus_mem_iff.mpr ⟨by linarith, by linarith⟩⟩
  have ha : Continuous (annulus_depth r) :=
    (continuous_norm.sub continuous_const).min (continuous_const.sub continuous_norm)
  have he : annulus_depth r x = r / 2 := by
    rw [annulus_depth, hr, min_eq_left (by linarith)]
    ring
  obtain ⟨p, hp', hmax⟩ := hc.exists_isMaxOn ⟨x, hm⟩
    (ha.continuousOn.mul ((continuousOn_gapBaseCurvature hs).mono inter_subset_left))
  refine ⟨p, hp', le_trans ?_ (hmax hm), fun y hy => hmax hy⟩
  change ε / 2 ≤ annulus_depth r x * κ x
  rw [he]
  linarith

/-- If the original curvature times radius exceeds ε, the selected
center has curvature one in units of ℓ and curvature at most two on
a closed ball of radius ε/4 in these units. -/
theorem white_curvature_selection (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E) ρ \ {0})) (hx : x ∈ S)
    (hr : ‖x‖ = r) (hr' : 2 * r < ρ)
    (hε : 0 < ε) (hk : ε ≤ r * κ x) :
    ∃ (p : E) (ℓ : ℝ), p ∈ S ∧ 0 < ℓ ∧ ℓ * κ p = 1 ∧ ℓ * ε ≤ 2 * r ∧
      closedBall p (ℓ * (ε / 4)) ⊆ whiteAnnulus r ∧
      IsCompact (S ∩ closedBall p (ℓ * (ε / 4))) ∧
      ∀ y ∈ S ∩ closedBall p (ℓ * (ε / 4)), ℓ * κ y ≤ 2 := by
  obtain ⟨p, hp', hm, hmax⟩ := exists_curvature_maximizer hs hp hx hr hr' hk
  have hpos : 0 < r := hr ▸ norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
  have hc := (half_pos hε).trans_le hm
  have hd : 0 < annulus_depth r p :=
    pos_of_mul_pos_left hc (gapBaseCurvature_nonneg _ _)
  have hk' : 0 < κ p := pos_of_mul_pos_right hc hd.le
  let ℓ := (κ p)⁻¹
  have hl : 0 < ℓ := inv_pos.mpr hk'
  have he : ℓ * κ p = 1 := inv_mul_cancel₀ hk'.ne'
  have hu : ℓ * ε ≤ 2 * annulus_depth r p := by
    have h := mul_le_mul_of_nonneg_left hm hl.le
    rw [← mul_left_comm, he, mul_one] at h
    linarith
  have hsub : closedBall p (ℓ * (ε / 4)) ⊆ closedBall p (annulus_depth r p / 2) :=
    closedBall_subset_closedBall (by linarith)
  have ha : closedBall p (ℓ * (ε / 4)) ⊆ whiteAnnulus r :=
    fun _ hy => (depth_half_ball hpos hd (hsub hy)).1
  refine ⟨p, ℓ, hp'.1, hl, he, hu.trans (by linarith [(depth_le_norm hpos p).2.2]), ha,
    hp.isCompact_inter (isCompact_closedBall _ _) (ha.trans (whiteAnnulus_subset hpos hr')), ?_⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨hy₁, hy₂⟩ := depth_half_ball hpos hd (hsub hy')
  have h := (mul_le_mul_of_nonneg_right hy₂ (gapBaseCurvature_nonneg S y)).trans
    (hmax _ ⟨hy, hy₁⟩)
  have hb : κ y ≤ 2 * κ p :=
    le_of_mul_le_mul_left (by linarith) hd
  calc
    _ ≤ ℓ * (2 * κ p) := mul_le_mul_of_nonneg_left hb hl.le
    _ = 2 := by rw [mul_left_comm, he, mul_one]

private theorem measurable_whiteAnnulus (r : ℝ) : MeasurableSet (whiteAnnulus r) :=
  isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet

private theorem eventually_outside_annulus (x : E) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∉ whiteAnnulus r := by
  by_cases hx : x = 0
  · subst x
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun h => (whiteAnnulus_subset hr (show 2 * r < 2 * r + 1 by linarith) h).2 rfl
  · filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.mpr hx))] with r hr
    intro h
    linarith [hr.2, (whiteAnnulus_mem_iff.mp h).2]

/-- The selected annuli lose all their curvature integral. This applies
both to the normalized area and to Hausdorff measure with diameter
squared as covering cost. No global finite-area hypothesis is needed. -/
theorem white_curvature_on_shrinking_annuli (hR : 0 < R)
    (hi : IntegrableOn (fun x => κ x ^ 2) (S ∩ closedBall (0 : E) R) μ) :
    Tendsto (fun r => ∫ x in S ∩ whiteAnnulus r, κ x ^ 2 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let T := S ∩ closedBall (0 : E) R
  let ν := μ.restrict T
  let k := fun x => κ x ^ 2
  have hi' : Integrable k ν := hi
  have hm := measurable_whiteAnnulus
  have ht : Tendsto (fun r => ∫ x, (whiteAnnulus r).indicator k x ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : E, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖k x‖)
      (Eventually.of_forall fun r => (hi'.indicator (hm r)).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun x => ?_) hi'.norm
      (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ whiteAnnulus r
      · exact le_of_eq (congrArg norm (indicator_of_mem hx _))
      · rw [indicator_of_notMem hx]
        exact (norm_zero.le.trans (norm_nonneg _))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_outside_annulus x] with r hr
      exact (indicator_of_notMem hr k).symm
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr
  have hsub : whiteAnnulus r ⊆ closedBall (0 : E) R :=
    sdiff_subset.trans (closedBall_subset_closedBall (by linarith [hr.2]))
  have he : whiteAnnulus r ∩ T = S ∩ whiteAnnulus r := by
    exact Set.ext fun x => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hsub h.2⟩⟩
  rw [integral_indicator (hm r)]
  unfold ν
  rw [Measure.restrict_restrict (hm r), he]

/-- If curvature decay fails, there is a fixed positive radius c in
curvature units for arbitrarily small compact windows with vanishing
curvature integral. Both the center and the unit of length tend to zero.
The integral still uses the original (unscaled) surface and measure. -/
theorem white_windows_of_nondecay (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E) ρ \ {0})) (hρ : 0 < ρ) (hR : 0 < R)
    (hi : IntegrableOn (fun x => κ x ^ 2) (S ∩ closedBall (0 : E) R) μ)
    (hbad : ¬Tendsto (fun x => ‖x‖ * κ x) (𝓝[S] 0) (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (p : E) (ℓ : ℝ), p ∈ S ∧ ‖p‖ < δ ∧ 0 < ℓ ∧ ℓ < δ ∧ ℓ * κ p = 1 ∧
        closedBall p (ℓ * c) ⊆ ball (0 : E) ρ \ {0} ∧
        IsCompact (S ∩ closedBall p (ℓ * c)) ∧
        (∀ y ∈ S ∩ closedBall p (ℓ * c), ℓ * κ y ≤ 2) ∧
        IntegrableOn (fun x => κ x ^ 2) (S ∩ closedBall p (ℓ * c)) μ ∧
        (∫ x in S ∩ closedBall p (ℓ * c), κ x ^ 2 ∂μ) < δ := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hbad
  push Not at hbad
  obtain ⟨ε, hε, hbad'⟩ := hbad
  let c := min (ε / 4) 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, min_le_right _ _, ?_⟩
  intro δ hδ
  have hsmall := (white_curvature_on_shrinking_annuli hR hi).eventually (gt_mem_nhds hδ)
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  have hb₀ : 0 < b := hb
  obtain ⟨x, hx, hr, hk⟩ := hbad' (min b (min (ρ / 2) (min (R / 2)
    (min (δ / 2) (δ * ε / 2))))) (by positivity)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (norm_nonneg _) (gapBaseCurvature_nonneg _ _))] at hk
  rw [dist_zero_right] at hr
  simp only [lt_min_iff] at hr
  obtain ⟨hb₁, hρ₁, hR₁, hδ₁, hε₁⟩ := hr
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
  have hρ' : 2 * ‖x‖ < ρ := by linarith
  obtain ⟨p, ℓ, hp', hl, he, hu, ha, _, hk'⟩ :=
    white_curvature_selection hs hp hx rfl hρ' hε hk
  have hc' : closedBall p (ℓ * c) ⊆ closedBall p (ℓ * (ε / 4)) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (min_le_left _ _) hl.le)
  have ha' := hc'.trans ha
  have hpA := ha' (mem_closedBall_self (mul_nonneg hl.le hc.le))
  have hs' := ha'.trans (whiteAnnulus_subset hx' hρ')
  have hT : S ∩ whiteAnnulus ‖x‖ ⊆ S ∩ closedBall (0 : E) R :=
    inter_subset_inter (Subset.refl _) (sdiff_subset.trans
      (closedBall_subset_closedBall (by linarith)))
  have ht := hi.mono_set hT
  have hT' := inter_subset_inter (Subset.refl S) ha'
  refine ⟨p, ℓ, hp', by linarith [(whiteAnnulus_mem_iff.mp hpA).2], hl,
    lt_of_mul_lt_mul_right (by linarith : ℓ * ε < δ * ε) hε.le, he, hs',
    hp.isCompact_inter (isCompact_closedBall _ _) hs',
    fun y hy => hk' _ ⟨hy.1, hc' hy.2⟩, ht.mono_set hT', ?_⟩
  refine (setIntegral_mono_set ht (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @hT' _)).trans_lt ?_
  exact hb' (show ‖x‖ ∈ Ioo (0 : ℝ) b from ⟨hx', hb₁⟩)

end RemovableSingularityLean.RemovalCriteria
