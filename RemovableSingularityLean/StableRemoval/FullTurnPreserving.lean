/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnDivergence
public import RemovableSingularityLean.Foundations.Extension
public import RemovableSingularityLean.StableRemoval.FullTurnGeometry
public import RemovableSingularityLean.Weights.InitialMeasure
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.SVLimit
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Positivity

public section

/-!
# Restricting the angular identity to a closed radial band

§7. A smooth function of the squared radius equals one precisely
on the selected band. All its positive integer powers have zero angular
derivative. Passing to the limit avoids any regularity assumption on
the two boundary levels.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "D" => fderiv ℝ
local notation "μ" => surfaceMeasure E3
local notation "A" r:arg R:arg => closedBall (0 : E3) R \ ball (0 : E3) r
local notation "P₀" => ball (0 : E3) 1 \ {(0 : E3)}

variable {S k : Set E3} {N : E3 → E3} {u : E3 → ℝ} {r R : ℝ}

theorem full_turn_finite_area (hs : embedded_surface S) (hk : IsCompact k) (hks : k ⊆ S) :
    μ k < ⊤ := by
  refine finite_area_of_compact_c1 ?_ hk hks
  intro x hx
  obtain ⟨g,hg⟩ := hs x hx
  exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩

private theorem full_turn_cutoff (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1) :
    ∃ χ : E3 → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, x ∈ A r R ↔ χ x = 1) ∧ tsupport χ ⊆ A (r/2) ((R+1)/2) ∧
      ∀ x n, D χ x (tubeCross n x) = 0 := by
  have hr' : 0 < r/2 := by linarith
  have hR' := hr.trans_le hrR
  have h₁ : (r/2)^2 < r^2 := (sq_lt_sq₀ hr'.le hr.le).mpr (by linarith)
  have h₂ : R^2 < ((R+1)/2)^2 :=
    (sq_lt_sq₀ hR'.le (by linarith)).mpr (by linarith)
  obtain ⟨g,hg,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo h₁ h₂)
  let χ := fun x : E3 => g (‖x‖^2)
  have hmem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : E3) :
      x ∈ A a b ↔ ‖x‖^2 ∈ Icc (a^2) (b^2) := by
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt,mem_Icc,
      sq_le_sq₀ ha.le (norm_nonneg x),sq_le_sq₀ (norm_nonneg x) hb.le,and_comm]
  refine ⟨χ,hg.comp (contDiff_norm_sq ℝ),fun x => hb (mem_range_self _),
    fun x => (hmem hr hR' x).trans (he _),?_,?_⟩
  · apply closure_minimal _ (isClosed_closedBall.sdiff isOpen_ball)
    intro x hx
    apply (hmem hr' (by linarith) x).mpr
    apply Ioo_subset_Icc_self
    rw [← hs]
    exact hx
  intro x n
  have hd := (hg.differentiable one_ne_zero _).hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have ho : ⟪x,tubeCross n x⟫ = 0 := by
    rw [real_inner_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct,tubeCross]
  change D (g ∘ fun z : E3 => ‖z‖^2) x (tubeCross n x) = 0
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,two_smul,add_apply,
    innerSL_apply_apply,ho,add_zero,map_zero]

private theorem full_turn_cutoff_limit {χ F : E3 → ℝ} {B : Set E3}
    (hm : MeasurableSet S) (hb : MeasurableSet B)
    (hk : IsCompact k) (ha : μ k < ⊤) (hks : k ⊆ S)
    (hχ : Continuous χ) (hχ' : ∀ x, χ x ∈ Icc 0 1) (he : ∀ x, x ∈ B ↔ χ x = 1)
    (ht : S ∩ tsupport χ ⊆ k) (hf : ContinuousOn F S)
    (hz : ∀ n : ℕ, (∫ x in S, χ x ^ (n+1) * F x ∂μ) = 0) :
    (∫ x in S ∩ B, F x ∂μ) = 0 := by
  let G := fun n : ℕ => fun x => χ x ^ (n+1) * F x
  let M := k.indicator (fun x => ‖F x‖)
  have hM : Integrable M ((μ).restrict S) := by
    apply (integrable_indicator_iff hk.measurableSet).mpr
    exact (sv_integrable hk.measurableSet ha (hf.norm.mono hks)
      hk (Subset.refl _) (fun _ hx _ => hx)).mono_measure Measure.restrict_le_self
  have hg (n) : AEStronglyMeasurable (G n) ((μ).restrict S) :=
    ((hχ.continuousOn.pow (n+1)).mul hf).aestronglyMeasurable hm
  have hd (n) : ∀ᵐ x ∂(μ).restrict S, ‖G n x‖ ≤ M x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    by_cases h : x ∈ k
    · rw [show M x = ‖F x‖ from indicator_of_mem h _,show G n x = _ from rfl,norm_mul,
        Real.norm_of_nonneg (pow_nonneg (hχ' x).1 _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hχ' x).1 (hχ' x).2)
    have h₀ : x ∉ tsupport χ := fun hy => h (ht ⟨hx,hy⟩)
    simp [G,M,h,image_eq_zero_of_notMem_tsupport h₀]
  have hl : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => G n x) atTop (𝓝 (B.indicator F x)) := by
    filter_upwards with x
    by_cases h : x ∈ B
    · simp [G,(he x).mp h,h]
    have hlt : χ x < 1 := lt_of_le_of_ne (hχ' x).2 (mt (he x).mpr h)
    have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one (hχ' x).1 hlt).mul_const (χ x * F x)
    simpa only [G,indicator_of_notMem h,pow_succ,mul_assoc,zero_mul] using ht'
  have h := tendsto_integral_of_dominated_convergence M hg hM hd hl
  have hzero : (∫ x in S, B.indicator F x ∂μ) = 0 :=
    tendsto_nhds_unique h (by simp only [G,hz]; exact tendsto_const_nhds)
  rwa [integral_indicator hb,Measure.restrict_restrict hb,inter_comm] at hzero

/-- The angular derivative integrates to zero on every closed annulus,
including any critical points on the two bounding spheres. -/
theorem full_turn_band_ibp (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1) (hu : ContDiff ℝ 1 u) :
    (∫ x in S ∩ A r R, D u x (tubeCross (N x) x) ∂μ) = 0 := by
  obtain ⟨χ,hχ,hb,he,ht,hd⟩ := full_turn_cutoff hr hrR hR
  have hk := hp.isCompact_inter_annulus (r := r/2) (R := (R+1)/2) (by linarith) (by linarith)
  have hks : S ∩ A (r/2) ((R+1)/2) ⊆ S := inter_subset_left
  have hf : ContinuousOn (fun x => D u x (tubeCross (N x) x)) S :=
    (hu.continuous_fderiv one_ne_zero).continuousOn.clm_apply
      ((tubeCrossL.continuous.comp_continuousOn hc).clm_apply continuousOn_id)
  refine full_turn_cutoff_limit (measurableSet_gap_surface hs)
    (measurableSet_closedBall.diff measurableSet_ball) hk (full_turn_finite_area hs hk hks)
    hks hχ.continuous hb he (inter_subset_inter_right S ht) hf ?_
  have hpow (m : ℕ) (x : E3) : D (fun y => χ y ^ m) x (tubeCross (N x) x) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [pow_succ]
      rw [fderiv_fun_mul ((hχ.pow m).differentiable one_ne_zero x)
        (hχ.differentiable one_ne_zero x),add_apply,smul_apply,smul_apply,hd,ih,smul_zero,
        smul_zero,add_zero]
  intro n
  have hsub : tsupport (fun y => χ y ^ (n+1) * u y) ⊆ tsupport χ := by
    refine closure_mono fun x hx h => hx ?_
    simp [h]
  have hz := (full_turn_ibp hs hc hn hk hks ((hχ.pow (n+1)).mul hu)
    (inter_subset_inter_right S (hsub.trans ht))).2
  refine Eq.trans (setIntegral_congr_fun (measurableSet_gap_surface hs) ?_) hz
  intro x _
  dsimp only
  rw [fderiv_fun_mul ((hχ.pow (n+1)).differentiable one_ne_zero x)
    (hu.differentiable one_ne_zero x),add_apply,smul_apply,smul_apply,hpow,smul_zero,
    add_zero,smul_eq_mul]

end RemovableSingularityLean.StableRemoval

/-!
# Invariance of surface area and radial area

§7. Use the group law to differentiate a transported test in
the initial point along the angular field. The derivative integrates
to zero on the fixed closed band. Approximation by smooth functions
gives invariance of the measure, including on the critical set.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "D" => fderiv ℝ
local notation "μ" => surfaceMeasure E3
local notation "P₀" => ball (0 : E3) 1 \ {(0 : E3)}

variable {S k : Set E3} {Y N : E3 → E3} {Φ : ℝ → E3 → E3} {r R : ℝ}

private theorem full_turn_measure_ext {ν ξ : Measure E3} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (he : ∀ u : E3 → ℝ, ContDiff ℝ 1 u → (∫ x, u x ∂ν) = ∫ x, u x ∂ξ) : ν = ξ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  choose g hg hε _ using fun n : ℕ => f.continuous.exists_contDiff_approx 1
    (ε := fun _ => 1 / ((n : ℝ)+1)) continuous_const (fun _ => by positivity)
  have hl (η : Measure E3) [IsFiniteMeasure η] :
      Tendsto (fun n => ∫ x, g n x ∂η) atTop (𝓝 (∫ x, f x ∂η)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 + ‖f‖)
      (fun n => (hg n).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      refine (norm_le_norm_sub_add (g n x) (f x)).trans (add_le_add ?_ (f.norm_coe_le_norm x))
      rw [← dist_eq_norm]
      exact (hε n x).le.trans (div_le_one_of_le₀ (by simp) (by positivity))
    filter_upwards with x
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hε n x).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact tendsto_nhds_unique_of_eventuallyEq (hl ν) (hl ξ)
    (Eventually.of_forall fun n => he (g n) (hg n))

private theorem full_turn_area_flow (hk : IsCompact k) (ha : μ k < ⊤)
    (hy : ContinuousOn Y k)
    (hb : ∀ u : E3 → ℝ, ContDiff ℝ 1 u → (∫ x in k, D u x (Y x) ∂μ) = 0)
    (h₀ : Φ 0 = id) (hc : ContDiff ℝ 1 (Function.uncurry Φ))
    (hadd : ∀ t s x, Φ (t+s) x = Φ t (Φ s x))
    (hφ : ∀ x ∈ k, ∀ t, Φ t x ∈ k ∧ HasDerivAt (fun s => Φ s x) (Y (Φ t x)) t) :
    ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k) := by
  have : IsFiniteMeasure ((μ).restrict k) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hct (t : ℝ) : ContDiff ℝ 1 (Φ t) := hc.comp (contDiff_prodMk_right t)
  intro t
  refine ⟨(hct t).continuous.measurable,full_turn_measure_ext ?_⟩
  intro u hu
  rw [integral_map (hct t).continuous.measurable.aemeasurable
    hu.continuous.aestronglyMeasurable]
  let F := fun s x => u (Φ s x)
  let V := fun x => D u x (Y x)
  let G := fun s x => V (Φ s x)
  have hv : ContinuousOn V k := (hu.continuous_fderiv one_ne_zero).continuousOn.clm_apply hy
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hv
  have hf (s) : Continuous (F s) := hu.continuous.comp (hct s).continuous
  have hd (x) (hx : x ∈ k) (s) : HasDerivAt (fun z => F z x) (G s x) s :=
    (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (hφ x hx s).2
  have hz (s) : (∫ x in k, G s x ∂μ) = 0 := by
    refine Eq.trans (setIntegral_congr_fun hk.measurableSet ?_)
      (hb (u ∘ Φ s) (hu.comp (hct s)))
    intro x hx
    have h : HasDerivAt (fun z => F z x) (G s x) (s+0) := by
      rw [add_zero]
      exact hd x hx s
    have h' := h.comp_const_add s 0
    simp only [F,hadd] at h'
    have h'' := ((hu.comp (hct s)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
      0 (hφ x hx 0).2
    rw [h₀,id_eq] at h''
    exact h'.unique h''
  have hD (s) : HasDerivAt (fun z => ∫ x in k, F z x ∂μ) 0 s := by
    have hgc : ContinuousOn (G s) k := hv.comp (hct s).continuous.continuousOn
      (fun x hx => (hφ x hx s).1)
    have hi : IntegrableOn (F s) k μ := sv_integrable hk.measurableSet ha
      (hf s).continuousOn hk (Subset.refl _) (fun _ hx _ => hx)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun _ => B) (s := univ) univ_mem
      (Eventually.of_forall fun z => (hf z).aestronglyMeasurable) hi
      (hgc.aestronglyMeasurable hk.measurableSet) ?_ (integrable_const _) ?_).2.congr_deriv (hz s)
    · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx z _ using hB _ (hφ x hx z).1
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx z _ using hd x hx z
  have h := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0
  simpa only [F,h₀,id_eq] using h

private theorem full_turn_radial_flow {φ : E3 → E3} (hk : MeasurableSet k)
    (hp : MeasurePreserving φ ((μ).restrict k) ((μ).restrict k))
    (hr : ∀ x ∈ k, ‖φ x‖ = ‖x‖) :
    MeasurePreserving φ (radialMeasure.restrict k) (radialMeasure.restrict k) := by
  let ρ := fun x : E3 => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
  have hm : Measurable ρ := (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  rw [radialMeasure,restrict_withDensity hk]
  refine ⟨hp.measurable,?_⟩
  ext B hB
  rw [Measure.map_apply hp.measurable hB,withDensity_apply _ (hp.measurable hB),
    withDensity_apply _ hB,← (hp.restrict_preimage hB).map_eq,
    lintegral_map hm hp.measurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem hk)] with x hx
  simp only [ρ,hr x hx]

/-- Every compact radial band admits a complete flow preserving both area
measures. The derivative and group laws hold at all times. -/
theorem full_turn_preserving (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1) :
    let k := S ∩ (closedBall (0 : E3) R \ ball (0 : E3) r)
    ∃ Φ : ℝ → E3 → E3, Φ 0 = id ∧ ContDiff ℝ 1 (Function.uncurry Φ) ∧
      (∀ t, Function.LeftInverse (Φ (-t)) (Φ t)) ∧
      (∀ t s x, Φ (t+s) x = Φ t (Φ s x)) ∧
      (∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k) ∧
        MeasurePreserving (Φ t) (radialMeasure.restrict k) (radialMeasure.restrict k)) ∧
      ∀ x ∈ k, ∀ t, Φ t x ∈ k ∧ ‖Φ t x‖ = ‖x‖ ∧
        HasDerivAt (fun u => Φ u x) (tubeCross (N (Φ t x)) (Φ t x)) t ∧
        (tubeCross (N x) x = 0 → Φ t x = x) := by
  intro k
  have hk : IsCompact k := hp.isCompact_inter_annulus hr hR
  have hks : k ⊆ S := inter_subset_left
  have hm (x) (hx : x ∈ k) (y) (hy : y ∈ S) (he : ‖y‖ = ‖x‖) : y ∈ k := by
    refine ⟨hy,?_⟩
    simpa only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,he] using hx.2
  obtain ⟨Φ,h₀,hcΦ,hleft,hadd,hφ⟩ := full_turn_compact_flow hs hc hn hk hks hm
  refine ⟨Φ,h₀,hcΦ,hleft,hadd,?_,hφ⟩
  let Z := fun x => tubeCross (N x) x
  have hZ : ContinuousOn Z k :=
    (tubeCrossL.continuous.comp_continuousOn (hc.mono hks)).clm_apply continuousOn_id
  have h := full_turn_area_flow hk (full_turn_finite_area hs hk hks) hZ
    (fun _ hu => full_turn_band_ibp hs hp hc hn hr hrR hR hu) h₀ hcΦ hadd
    (fun x hx t => ⟨(hφ x hx t).1,(hφ x hx t).2.2.1⟩)
  intro t
  exact ⟨h t,full_turn_radial_flow hk.measurableSet (h t) (fun x hx => (hφ x hx t).2.1)⟩

end RemovableSingularityLean.StableRemoval
