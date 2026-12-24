/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksForm
public import RemovableSingularityLean.RemovalCriteria.SlideDisksCapacity
public import RemovableSingularityLean.RemovalCriteria.SlideDisksStationary
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability after adjoining the puncture

§3. A cutoff in a small ball gives ambient C¹ fields supported off
zero. Compare their integrated second variations on the same window,
using the small area of the ball and the small Dirichlet integral of the
cutoff. This applies on every open subset, with no global orientation.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {S W V : Set E} {G : E → E → ℝ} {ν Y Z : E → E} {f : E → ℝ}
variable {l U C M : ℝ} {μ : Measure E}

private theorem fieldJet_mul (hY : ContDiff ℝ 1 Y) (hf : ContDiff ℝ 1 f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {x : E} (hM : ‖fieldJet Y x‖ ≤ M) :
    ‖fieldJet ((1 - f) • Y) x‖ ≤ M * (1 + ‖fderiv ℝ f x‖) := by
  have hM' := (norm_nonneg _).trans hM
  simp only [fieldJet, Prod.norm_def, max_le_iff] at hM ⊢
  have hφ : ContDiff ℝ 1 (1 - f) := contDiff_const.sub hf
  have hb' : ‖(1 - f) x‖ ≤ 1 := by
    rw [Pi.sub_apply, Pi.one_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hb _).2)]
    exact sub_le_self _ (hb _).1
  have hder : ‖fderiv ℝ (1 - f) x‖ = ‖fderiv ℝ f x‖ := by
    change ‖fderiv ℝ ((fun _ : E => (1 : ℝ)) - f) x‖ = _
    rw [fderiv_sub (differentiableAt_const _) (hf.differentiable one_ne_zero x)]
    simp
  rw [mul_add, mul_one]
  refine ⟨?_, ?_, hM.2.2.trans (le_add_of_nonneg_right (by positivity))⟩
  · change ‖(1 - f) x • Y x‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans
      (hM.1.trans (le_add_of_nonneg_right (by positivity)))
  · rw [fderiv_smul (hφ.differentiable one_ne_zero x) (hY.differentiable one_ne_zero x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, hder, mul_comm _ (‖Y x‖)]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hb').trans hM.2.1)
      (mul_le_mul_of_nonneg_right hM.1 (norm_nonneg _))

private theorem compact_hessian_bound {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {D : E × E → J} {H : J → ℝ} {K : Set (E × E)}
    (hk : IsCompact K) (hc : Continuous D) (hh : ∀ p ∈ K, ContDiffAt ℝ 2 H (D p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ v : J, ‖fderiv ℝ (fderiv ℝ H) (D p) v v‖ ≤ C * ‖v‖ ^ 2 := by
  let L := fun p => fderiv ℝ (fderiv ℝ H) (D p)
  have ha : ContinuousOn (fun p => ‖L p‖) K := by
    intro p hp
    have h' := ((hh p hp).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
    exact (h'.norm.comp (f := D) hc.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn ha
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p hp v
  have hK : ‖L p‖ ≤ max C 0 := (le_abs_self _).trans ((hC p hp).trans (le_max_left C 0))
  rw [sq, ← mul_assoc]
  exact ((L p v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (((L p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _))

private theorem cofactor_hessian_bound
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hk : IsCompact (closure W)) (hw : closure W ⊆ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ W, ∀ n : E, ‖n‖ = 1 → ∀ X : E → E,
      ‖secondVariationDensity G X x n‖ ≤ C * ‖fieldJet X x‖ ^ 2 := by
  let I := ContinuousLinearMap.id ℝ E
  let H := cofactorJetEnergy G
  let D := fun p : E × E => (p.1, I, p.2)
  have hc : Continuous D := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hh (p) (hp : p ∈ closure W ×ˢ sphere (0 : E) 1) : ContDiffAt ℝ 2 H (D p) := by
    have hn : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
    refine contDiffAt_cofactorJetEnergy ?_
    simpa only [D, I, cofactorNormal_id] using hg _ (hw hp.1) _ (norm_ne_zero_iff.mp
      (show ‖p.2‖ ≠ 0 by rw [hn]; exact one_ne_zero))
  obtain ⟨C, hC, hC'⟩ := compact_hessian_bound (hk.prod (isCompact_sphere _ _)) hc hh
  refine ⟨C, hC, ?_⟩
  intro x hx n hn X
  exact hC' (x, n) ⟨subset_closure hx, by simpa only [mem_sphere, dist_zero_right] using hn⟩
    (fieldJet X x)

private theorem window_variation_error
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, ContDiff ℝ 1 f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ x ∈ W, ∀ n : E, ‖n‖ = 1 →
      ‖secondVariationDensity G ((1 - f) • Y) x n - secondVariationDensity G Y x n‖ ≤
        C * (1 + ‖fderiv ℝ f x‖ ^ 2) := by
  obtain ⟨K, hK, hK'⟩ := cofactor_hessian_bound hg hk hw
  have hc : Continuous (fieldJet Y) :=
    hY.continuous.prodMk ((hY.continuous_fderiv one_ne_zero).prodMk continuous_const)
  obtain ⟨L, hL⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K * L ^ 2 * 3 + 1, by positivity, ?_⟩
  intro f hf hb x hx n hn
  let d := ‖fderiv ℝ f x‖
  have hM := hL _ (subset_closure hx)
  have he := hK' x hx n hn
  calc
    _ ≤ K * (L * (1 + d)) ^ 2 + K * L ^ 2 :=
      (norm_sub_le _ _).trans (add_le_add
        ((he _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (fieldJet_mul hY hf hb hM) 2) hK))
        ((he _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hM 2) hK)))
    _ = K * L ^ 2 * ((1 + d) ^ 2 + 1) := by ring
    _ ≤ K * L ^ 2 * (3 * (1 + d ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - d), sq_nonneg d])
        (by positivity)
    _ ≤ (K * L ^ 2 * 3 + 1) * (1 + d ^ 2) := by
      rw [← mul_assoc, add_mul, one_mul]
      exact le_add_of_nonneg_right (by positivity)

private theorem variation_eq_of_local_field (G : E → E → ℝ) {x : E} (n : E)
    (h : Y =ᶠ[𝓝 x] Z) :
    secondVariationDensity G Y x n = secondVariationDensity G Z x n := by
  rw [secondVariationDensity, secondVariationDensity, fieldJet, fieldJet, h.eq_of_nhds, h.fderiv_eq]

private theorem variation_integral_eq_of_support
    (G : E → E → ℝ) (ν : E → E) (S : Set E)
    (ho : IsOpen W) (hv : IsOpen V) (hw : tsupport Y ⊆ W) (hV : tsupport Y ⊆ V) :
    (∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) =
      ∫ x in S ∩ V, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E) := by
  have hz (x : E) (hx : x ∉ tsupport Y) : secondVariationDensity G Y x (ν x) = 0 := by
    rw [variation_eq_of_local_field G _ (notMem_tsupport_iff_eventuallyEq.mp hx)]
    have hzero : fieldJet 0 x = 0 := by ext <;> simp [fieldJet]
    rw [secondVariationDensity, hzero, map_zero]
  rw [inter_comm, ← Measure.restrict_restrict ho.measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@hw x) hx)),
    inter_comm S V, ← Measure.restrict_restrict hv.measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@hV x) hx))]

private theorem integral_cutoff_error [IsFiniteMeasure μ] {a b d : E → ℝ} {D : Set E}
    (hC : 0 < C) (ha : Integrable a μ) (hb : Integrable b μ)
    (hd : Integrable d μ) (hd' : ∀ x, 0 ≤ d x)
    (he : ∀ x ∉ D, a x = b x)
    (hbound : ∀ᵐ x ∂μ, ‖a x - b x‖ ≤ C * (1 + d x)) :
    (∫ x, a x ∂μ) - (∫ x, b x ∂μ) ≤ C * (μ.real D + ∫ x, d x ∂μ) := by
  have hz (x : E) (hx : x ∉ D) : a x - b x = 0 := sub_eq_zero.mpr (he _ hx)
  rw [← integral_sub ha hb, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ x in D, C * (1 + d x) ∂μ := by
      refine integral_mono_ae (ha.sub hb).integrableOn
        (((integrable_const (1 : ℝ)).add hd).const_mul C).integrableOn ?_
      filter_upwards [ae_restrict_of_ae hbound] with x hx
      exact (le_abs_self _).trans hx
    _ = C * (μ.real D + ∫ x in D, d x ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hd.integrableOn,
        setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (setIntegral_le_integral hd (Eventually.of_forall hd'))) hC.le

private theorem punctured_support (hsub : tsupport Y ⊆ W) (h₁ : f =ᶠ[𝓝 0] 1) :
    tsupport ((1 - f) • Y) ⊆ W \ {(0 : E)} := by
  refine subset_sdiff.mpr ⟨(tsupport_smul_subset_right (1 - f) Y).trans hsub, ?_⟩
  rw [disjoint_singleton_right]
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [h₁] with x hx
  change (1 - f) x • Y x = 0
  simp only [Pi.sub_apply, hx, sub_self, zero_smul]

private theorem window_integrable_secondVariation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W) :
    IntegrableOn (fun x => secondVariationDensity G Y x (ν x)) (S ∩ W) (surfaceMeasure E) := by
  obtain ⟨_, _, _, hδ, h₀, hf, he, _⟩ := hstat Y
    (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hk hw hsub
  exact (window_secondVariation hl hb hh hg hs hstat hν hn ho hk hw hY hsub hδ h₀ hf he).1

/-- A cutoff in any neighborhood of the puncture removes it from the support
of the field while increasing its second variation by less than ε. -/
theorem white_cutoff_variation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (h₀ : (0 : E) ∈ S)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    {D : Set E} (hD : D ∈ 𝓝 (0 : E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ f =ᶠ[𝓝 0] 1 ∧ (∀ x ∉ D, f =ᶠ[𝓝 x] 0) ∧
      (∫ x in S ∩ W, secondVariationDensity G ((1 - f) • Y) x (ν x) ∂(surfaceMeasure E)) <
        (∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E)) + ε := by
  let μ := (surfaceMeasure E).restrict (S ∩ W)
  let q := fun X x => secondVariationDensity G X x (ν x)
  obtain ⟨hm, hμ⟩ := area_finite_of_euclidean_stationary hl hb hstat ho hk hw
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hμ.ne
  obtain ⟨C, hC, hbound⟩ := window_variation_error hg hk hw hY
  have hm' : μ ≤ (surfaceMeasure E).restrict S := Measure.restrict_mono_set _ inter_subset_left
  have he : 0 < ε / (2 * C) := div_pos hε (by positivity)
  obtain ⟨r, f, _, hrD, hr, hf, hb', h₁, hf₀, hi, he'⟩ :=
    small_embedded_log_cutoff_in hs h₀ hm' hD he
  refine ⟨f, hf, h₁, fun x hx => hf₀ x (fun h => hx (hrD h)), ?_⟩
  let Z := (1 - f) • Y
  have hZ : ContDiff ℝ 1 Z := (contDiff_const.sub hf).smul hY
  have hsub' : tsupport Z ⊆ W \ {(0 : E)} := punctured_support hsub h₁
  have heq (x) (hx : x ∉ closedBall (0 : E) r) : q Z x = q Y x := by
    refine variation_eq_of_local_field G _ ?_
    filter_upwards [hf₀ _ hx] with y hy
    change (1 - f) y • Y y = Y y
    simp only [Pi.sub_apply, hy, Pi.zero_apply, Pi.one_apply, sub_zero, one_smul]
  have hI' : Integrable (q Z) μ := window_integrable_secondVariation hl hb hh hg hs hstat
    hν hn ho hk hw hZ (hsub'.trans sdiff_subset)
  have hJ : Integrable (q Y) μ := window_integrable_secondVariation hl hb hh hg hs hstat
    hν hn ho hk hw hY hsub
  have hest := integral_cutoff_error hC hI' hJ hi (fun _ => sq_nonneg _)
    heq (by
      filter_upwards [ae_restrict_mem hm] with x hx
      exact hbound f hf hb' x hx.2 _ (hn _ hx.1).1)
  have hlt : C * (μ.real (closedBall 0 r) + ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) < ε := by
    refine (mul_lt_mul_of_pos_left (add_lt_add hr he') hC).trans_eq ?_
    field_simp
    ring
  exact sub_lt_iff_lt_add'.mp (hest.trans_lt hlt)

private theorem lift_window_secondVariation (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (h₀ : (0 : E) ∈ S)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (hpos : ∀ Z : E → E, ContDiff ℝ 1 Z → tsupport Z ⊆ W \ {(0 : E)} →
      0 ≤ ∫ x in S ∩ W, secondVariationDensity G Z x (ν x) ∂(surfaceMeasure E)) :
    0 ≤ ∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂(surfaceMeasure E) := by
  by_contra! hneg
  obtain ⟨f, hf, h₁, _, hlt⟩ := white_cutoff_variation hl hb hh hg hs hstat hν hn h₀
    ho hk hw hY hsub univ_mem (neg_pos.mpr hneg)
  rw [add_neg_cancel] at hlt
  exact hlt.not_ge (hpos _ ((contDiff_const.sub hf).smul hY) (punctured_support hsub h₁))

/-- For an embedded stationary surface the critical dimension permits
removing a point from the test window without changing stability. -/
theorem stable_of_punctured_euclidean (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B)
    (h₀ : (0 : E) ∈ S) (hv : V ⊆ B)
    (hstab : stable (N := E) G S (V \ {0})) :
    stable (N := E) G S V := by
  obtain ⟨ν, hν, _, hn⟩ := exists_measurable_unit_normal hs
  have hp := (stable_iff_window_secondVariation hl hb hh hg hs hstat hν hn
    (sdiff_subset.trans hv)).mp hstab
  refine (stable_iff_window_secondVariation hl hb hh hg hs hstat hν hn hv).mpr ?_
  intro Y hY W ho hk hw hsub
  refine lift_window_secondVariation hl hb hh hg hs hstat hν hn h₀ ho hk (hw.trans hv)
    hY hsub ?_
  intro Z hZ hsup
  have hsup' := hsup.trans sdiff_subset
  have hc : HasCompactSupport Z :=
    hk.of_isClosed_subset (isClosed_tsupport Z) (hsup'.trans subset_closure)
  obtain ⟨D, ho', hz, hd, hk'⟩ := exists_open_between_and_isCompact_closure hc
    (ho.sdiff isClosed_singleton) hsup
  rw [variation_integral_eq_of_support G ν S ho ho' hsup' hz]
  exact hp Z hZ D ho' hk' (hd.trans (sdiff_subset_sdiff_left (subset_closure.trans hw))) hz

/-- Stability of the surface before insertion passes to the completed
surface on every subdomain of the coordinate ball. -/
theorem stable_insert_of_stationary (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface (insert 0 S)) (hstat : stationary (N := E) G (insert 0 S) B)
    (h₀ : (0 : E) ∉ S) (hv : V ⊆ B) (hstab : stable (N := E) G S (V \ {0})) :
    stable (N := E) G (insert 0 S) V := by
  refine stable_of_punctured_euclidean hl hb hh hg hs hstat (mem_insert _ _) hv ?_
  exact (hstab.mono sdiff_subset).insert_of_notMem h₀ (fun h => h.2 rfl)

/-- Embedded extension, stationarity and transfer of stability on every
smaller open set from a single matching comparison piece. -/
theorem stable_extension_of_one_comparison_piece (hl : 0 < l) (hlu : l ≤ U)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hb : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U)
    (hell : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v)
    (hr : ∀ y ∈ B, ∀ z, ‖z‖ = 1 →
      ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
      ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
      ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧
    ∀ {S : Set E} {h : ℝ} {w : E} {v : ℝ → E → ℝ},
      proper_in S P₀ → embedded_surface S → stationary (N := E) G S P₀ →
      0 < h → h ≤ h₀ → ‖w‖ = 1 → comparisonDisks (fun y => G (h • y)) w v d →
      let T := (fun x : E => h • x) ⁻¹' S
      ∀ V : Set T, IsOpen V →
        (∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, (x : E)⟫| ≤ 1 / 2) →
        (0 : E) ∈ closure (Subtype.val '' V) →
        (∀ x ∈ frontier V, ‖diskBase w x‖ = 1 ∧ graphHeight w (v 0) x = 0) →
        v 0 0 = 0 ∧ S =ᶠ[𝓝 (0 : E)] (fun x : E => h • x) '' puncturedDisk w (v 0) ∧
          embedded_surface (insert 0 S) ∧ stationary (N := E) G (insert 0 S) B ∧
          ∀ V : Set E, IsOpen V → V ⊆ B → stable (N := E) G S (V \ {0}) →
            stable (N := E) G (insert 0 S) V := by
  obtain ⟨d, h₀, hd, hh₀, hp⟩ := stationary_extension_of_one_comparison_piece hl hlu hh hg
    hb hell hr
  refine ⟨d, h₀, hd, hh₀, ?_⟩
  intro S h w v hproper hs hstat hpos hsmall hw hv T V ho hcy hz hbdy
  obtain ⟨hv₀, he, hemb, hstat'⟩ := hp hproper hs hstat hpos hsmall hw hv V ho hcy hz hbdy
  refine ⟨hv₀, he, hemb, hstat', ?_⟩
  intro W _ hW hstab
  exact stable_insert_of_stationary hl (fun y hy z hz => (hb y hy z hz).1) hh
    (fun y hy z hz => (hg y hy z hz).of_le (by norm_num)) hemb hstat'
    (fun h => (hproper.1 h).2 rfl) hW hstab

end RemovableSingularityLean.RemovalCriteria
