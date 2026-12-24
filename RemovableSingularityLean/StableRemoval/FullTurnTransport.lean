/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnWeighted
public import RemovableSingularityLean.Weights.InitialRadius
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Bad initial points for the spherical turn

§7. The dimensionless radius is 1-Lipschitz in orbit
time. Sample a finite cover of the time interval fixed before the
energy parameter is chosen. The error constant may depend on the
fixed threshold as in §7. Every path reaching the lower threshold
has a sample below twice that threshold. Invariance and the uniform
transport estimate control the mass at those starting points.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff ENNReal NNReal

local notation "μ" => radialMeasure
local notation "P₀" => ball (0 : E3) 1 \ {(0 : E3)}

variable {S k : Set E3} {N : E3 → E3} {Φ : ℝ → E3 → E3}
    {f Δ : E3 → ℝ} {T l ε D : ℝ}

/-- The scaled curvature is bounded by the reciprocal relative radius. -/
theorem full_turn_curvature {x : E3} (hx : x ∈ S) (hx' : x ≠ 0)
    (hl : 0 < l) (hd : l ≤ relativeCurvatureRadius S x) :
    ‖x‖ * gapBaseCurvature S x ≤ l⁻¹ := by
  have hh := ((le_div_iff₀ (norm_pos_iff.mpr hx')).mp hd).trans
    (cappedRadius_le_reciprocal hx (‖x‖ / 100))
  have hu := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one
    (gapBaseCurvature_nonneg S x))).mp hh
  rw [← one_div,le_div_iff₀ hl]
  linarith only [hu,mul_nonneg hl.le (norm_nonneg x)]

/-- Bound the intrinsic displacement in the actual radius units. -/
theorem full_turn_intrinsic {X : ℝ → E3} {r : ℝ} (hr : 0 < r)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hX : ∀ t, X t ∈ S ∧ ‖X t‖ = r ∧ HasDerivAt X (tubeCross (N (X t)) (X t)) t)
    (s t : ℝ) :
    intrinsicEDist S (X s) (X t) ≤ ENNReal.ofReal (r * dist s t) := by
  have h (a b : ℝ) (hab : a ≤ b) :
      intrinsicEDist S (X a) (X b) ≤ ENNReal.ofReal (r * (b-a)) := by
    let Y := fun z => X (z+a)
    have hl : LipschitzOnWith (⟨r,hr.le⟩ : ℝ≥0) Y (Icc 0 (b-a)) := by
      refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun z => tubeCross (N (X (z+a))) (X (z+a)))
        (fun z _ => ((hX (z+a)).2.2.comp_add_const z a).hasDerivWithinAt) ?_
      intro z _
      change ‖tubeCross (N (X (z+a))) (X (z+a))‖ ≤ r
      apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
      rw [tubeCross_norm_sq,(hn _ (hX _).1).1,one_pow,one_mul,(hX _).2.1]
      exact sub_le_self _ (sq_nonneg _)
    have he := intrinsicEDist_le_of_lipschitzOnWith (sub_nonneg.mpr hab)
      (S := S) (fun z _ => (hX (z+a)).1) hl
    simpa only [Y,zero_add,sub_add_cancel] using! he
  rcases le_total s t with hst|hts
  · rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s t hst
  rw [intrinsicEDist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hts)]
  exact h t s hts

theorem full_turn_relative_change {X : ℝ → E3} {r : ℝ} (hp : proper_in S P₀)
    (hr : 0 < r) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hX : ∀ t, X t ∈ S ∧ ‖X t‖ = r ∧ HasDerivAt X (tubeCross (N (X t)) (X t)) t)
    (s t : ℝ) :
    |relativeCurvatureRadius S (X s) - relativeCurvatureRadius S (X t)| ≤ dist s t := by
  have h := (initial_radius_lipschitz hp (hX s).1 (hX t).1).trans
    (full_turn_intrinsic hr hn hX s t)
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le dist_nonneg)] at h
  unfold relativeCurvatureRadius
  rw [(hX s).2.1,(hX t).2.1] at h ⊢
  rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm]
  exact h

theorem full_turn_grid (T : ℝ) (hl : 0 < l) :
    ∃ U : Finset ℝ, (∀ s ∈ U, s ∈ Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ s ∈ U, dist s t < l := by
  obtain ⟨U,hu,h⟩ := (isCompact_Icc (a := 0) (b := T)).elim_nhds_subcover
    (fun s => ball s l) (fun s _ => ball_mem_nhds _ hl)
  refine ⟨U,hu,?_⟩
  intro t ht
  obtain ⟨s,hs,hst⟩ := mem_iUnion₂.mp (h ht)
  exact ⟨s,hs,by rw [dist_comm]; exact hst⟩

theorem full_turn_integrable [IsFiniteMeasure ((μ).restrict k)] (hk : IsCompact k)
    (hf : ContinuousOn f k) : IntegrableOn f k μ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  exact Integrable.mono' (integrable_const C) (hf.aestronglyMeasurable hk.measurableSet)
    (by filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hC x hx)

theorem full_turn_swap {φ : E3 → E3}
    (hp : MeasurePreserving φ ((μ).restrict k) ((μ).restrict k)) (hf : IntegrableOn f k μ) :
    IntegrableOn (f ∘ φ) k μ ∧ (∫ x in k, f (φ x) ∂μ) = ∫ x in k, f x ∂μ := by
  have ha : Integrable f (((μ).restrict k).map φ) := by rw [hp.map_eq]; exact hf
  refine ⟨(integrable_map_measure ha.aestronglyMeasurable hp.measurable.aemeasurable).mp ha,?_⟩
  exact (integral_map hp.measurable.aemeasurable ha.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

/-- Accumulated scaled curvature on a trajectory up to time T. -/
@[expose] noncomputable def fullTurnCost (S : Set E3) (Φ : ℝ → E3 → E3) (T : ℝ) (x : E3) : ℝ :=
  ∫ t in Ioc 0 T, ‖Φ t x‖ * gapBaseCurvature S (Φ t x)

theorem full_turn_cost_continuous (hs : embedded_surface S) (hk : IsCompact k) (hks : k ⊆ S)
    (hc : Continuous (Function.uncurry Φ)) (hm : ∀ t, MapsTo (Φ t) k k) (T : ℝ) :
    ContinuousOn (fullTurnCost S Φ T) k := by
  let E := fun y => ‖y‖ * gapBaseCurvature S y
  let H := fun x t => E (Φ t x)
  have he : ContinuousOn E k := continuous_norm.continuousOn.mul
    ((continuousOn_gapBaseCurvature hs).mono hks)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn he
  intro x hx
  refine tendsto_integral_filter_of_dominated_convergence (F := H) (f := H x)
    («μ» := volume.restrict (Ioc 0 T)) (fun _ => B) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have ha : Continuous (H y) := continuousOn_univ.mp
      (he.comp (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun s _ => hm s hy))
    exact ha.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact Eventually.of_forall fun t => hB _ (hm t hy)
  filter_upwards with t
  have h : ContinuousOn (fun y => E (Φ t y)) k :=
    he.comp (hc.comp (continuous_const.prodMk continuous_id)).continuousOn (hm t)
  exact h x hx

/-- All good initial points on the compact band. The support restriction
is unnecessary here, since mass is tested with the square of f. -/
@[expose] def fullTurnGood (S k : Set E3) (Φ : ℝ → E3 → E3) (T l ε : ℝ) : Set E3 :=
  {x ∈ k | fullTurnCost S Φ T x < ε ∧
    ∀ t ∈ Icc 0 T, l ≤ relativeCurvatureRadius S (Φ t x)}

private theorem full_turn_below {F : E3 → ℝ} (hk : IsCompact k) (hf : ContinuousOn F k)
    (a : ℝ) : MeasurableSet {x ∈ k | F x < a} := by
  have h := (hf.preimage_isClosed_of_isClosed hk.isClosed (isClosed_Ici (a := a))).measurableSet
  have he : {x ∈ k | F x < a} = k \ (k ∩ F ⁻¹' Ici a) := by
    ext x
    simp only [mem_ofPred_eq,Set.mem_sdiff,mem_inter_iff,mem_preimage,mem_Ici]
    by_cases hx : x ∈ k <;> simp [hx]
  rw [he]
  exact hk.measurableSet.diff h

theorem full_turn_good_measurable (hs : embedded_surface S) (hp : proper_in S P₀)
    (hk : IsCompact k) (hks : k ⊆ S)
    (hc : Continuous (Function.uncurry Φ)) (hm : ∀ t, MapsTo (Φ t) k k) (T l ε : ℝ) :
    MeasurableSet (fullTurnGood S k Φ T l ε) := by
  let B := fun t => relativeCurvatureRadius S ∘ Φ t
  have hB (t) : ContinuousOn (B t) k := ((initial_radius_continuous hs hp).mono hks).comp
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn (hm t)
  have hC : IsClosed (⋂ t ∈ Icc 0 T, k ∩ B t ⁻¹' Ici l) :=
    isClosed_iInter fun t => isClosed_iInter fun _ =>
      (hB t).preimage_isClosed_of_isClosed hk.isClosed isClosed_Ici
  have he : fullTurnGood S k Φ T l ε = {x ∈ k | fullTurnCost S Φ T x < ε} ∩
      ⋂ t ∈ Icc 0 T, k ∩ B t ⁻¹' Ici l := by
    ext x
    simp only [fullTurnGood,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage,
      B,Function.comp_apply,mem_Ici]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun t ht => ⟨h.1,h.2.2 t ht⟩⟩,
      fun h => ⟨h.1.1,h.1.2,fun t ht => (h.2 t ht).2⟩⟩
  rw [he]
  exact (full_turn_below hk (full_turn_cost_continuous hs hk hks hc hm T) ε).inter hC.measurableSet

/-- The good set has small complement for fixed thresholds. The grid
depends only on the threshold and duration. The small-radius term is
evaluated in the original measure, independently of the flow. -/
theorem full_turn_bad_mass {U : Finset ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hk : IsCompact k) (hks : k ⊆ S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hc : Continuous (Function.uncurry Φ))
    (hφ : ∀ x ∈ k, ∀ t, Φ t x ∈ k ∧ ‖Φ t x‖ = ‖x‖ ∧
      HasDerivAt (fun z => Φ z x) (tubeCross (N (Φ t x)) (Φ t x)) t)
    (hP : ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k))
    (hf : ContinuousOn f k) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hu : ∀ s ∈ U, s ∈ Icc 0 T) (hgrid : ∀ t ∈ Icc 0 T, ∃ s ∈ U, dist s t < l)
    (hΔ : (∫ x in k, f x^2 * min 1 (fullTurnCost S Φ T x)^2 ∂μ) ≤ D)
    (htr : ∀ t ∈ Icc 0 T, (∫ x in k, (f (Φ t x) - f x)^2 ∂μ) ≤ D) :
    (∫ x in k \ fullTurnGood S k Φ T l ε, f x^2 ∂μ) ≤
      (ε^2)⁻¹ * D + U.card * (2 * ((∫ x in {x ∈ k | relativeCurvatureRadius S x < 2*l},
        f x^2 ∂μ) + D)) := by
  have h₀ (x) (hx : x ∈ k) : x ≠ 0 := (hp.1 (hks hx)).2
  have := full_turn_finite_radial hs hk hks (fun h => h₀ _ h rfl)
  let G := fullTurnGood S k Φ T l ε
  let B := {x ∈ k | relativeCurvatureRadius S x < 2*l}
  let A := fun x => f x^2 * min 1 (fullTurnCost S Φ T x)^2
  let V := B.indicator (fun x => f x^2)
  let R := fun t x => 2 * (V (Φ t x) + (f (Φ t x) - f x)^2)
  have hm (t) : MapsTo (Φ t) k k := fun x hx => (hφ x hx t).1
  have hG := full_turn_good_measurable hs hp hk hks hc hm T l ε
  have hb : MeasurableSet B := full_turn_below hk ((initial_radius_continuous hs hp).mono hks) _
  have hi : IntegrableOn (fun x => f x^2) k μ := full_turn_integrable hk (hf.pow 2)
  have hiV : IntegrableOn V k μ := hi.indicator hb
  have hiA : IntegrableOn A k μ := full_turn_integrable hk
    ((hf.pow 2).mul (((continuousOn_const (c := (1:ℝ))).inf
      (full_turn_cost_continuous hs hk hks hc hm T)).pow 2))
  have hiD (t) : IntegrableOn (fun x => (f (Φ t x) - f x)^2) k μ :=
    full_turn_integrable hk (((hf.comp (hc.comp
      (continuous_const.prodMk continuous_id)).continuousOn (hm t)).sub hf).pow 2)
  have hiR (t) (_ : t ∈ U) : IntegrableOn (R t) k μ :=
    ((full_turn_swap (hP t) hiV).1.add (hiD t)).const_mul _
  have hR (t) (ht : t ∈ U) : (∫ x in k, R t x ∂μ) ≤ 2 * ((∫ x in B, f x^2 ∂μ) + D) := by
    obtain ⟨hi',he'⟩ := full_turn_swap (hP t) hiV
    unfold R
    have hi'' : IntegrableOn (fun x => V (Φ t x)) k μ := hi'
    rw [integral_const_mul,integral_add hi'' (hiD t)]
    have hV : (∫ x in k, V (Φ t x) ∂μ) = ∫ x in B, f x^2 ∂μ := by
      rw [he']
      unfold V
      rw [integral_indicator hb,Measure.restrict_restrict hb,inter_eq_left.mpr
        (show B ⊆ k from fun _ h => h.1)]
    rw [hV]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (htr t (hu t ht)) _) zero_le_two
  let Z := fun x => (ε^2)⁻¹ * A x + ∑ t ∈ U, R t x
  have hiZ : IntegrableOn Z k μ := (hiA.const_mul _).add (integrable_finsetSum U hiR)
  have hpos (t x) : 0 ≤ R t x := by
    have hp : 0 ≤ V (Φ t x) := indicator_nonneg (fun _ _ => sq_nonneg _) _
    unfold R
    positivity
  have hdom (x) (hx : x ∈ k \ G) : f x^2 ≤ Z x := by
    have ha : 0 ≤ (ε^2)⁻¹ * A x := by unfold A; positivity
    by_cases h : fullTurnCost S Φ T x < ε
    · have hnot : ¬∀ t ∈ Icc 0 T, l ≤ relativeCurvatureRadius S (Φ t x) :=
        fun hall => hx.2 ⟨hx.1,h,hall⟩
      push Not at hnot
      obtain ⟨t,ht,ht'⟩ := hnot
      obtain ⟨s,hs',hst⟩ := hgrid t ht
      have hh := full_turn_relative_change (X := fun z => Φ z x) hp (norm_pos_iff.mpr (h₀ x hx.1)) hn
        (fun z => ⟨hks (hφ x hx.1 z).1,(hφ x hx.1 z).2⟩) s t
      have hsB : Φ s x ∈ B := ⟨hm s hx.1,by linarith only [(abs_le.mp hh).2,hst,ht']⟩
      refine le_trans ?_ (le_add_of_nonneg_left ha)
      refine le_trans ?_ (Finset.single_le_sum (f := fun z => R z x) (fun z _ => hpos z x) hs')
      unfold R V
      rw [indicator_of_mem hsB]
      linarith only [sq_nonneg (2 * f (Φ s x) - f x)]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hpos t x))
    rw [← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hε)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (le_min hε' (le_of_not_gt h)) 2)
      (sq_nonneg _)
  have h₁ := setIntegral_mono_on (hi.mono_set sdiff_subset) (hiZ.mono_set sdiff_subset)
    (hk.measurableSet.diff hG) hdom
  have h₂ : (∫ x in k \ G, Z x ∂μ) ≤ ∫ x in k, Z x ∂μ := by
    apply setIntegral_mono_set (s := k \ G) hiZ _ (Eventually.of_forall fun _ h => h.1)
    exact Eventually.of_forall fun x => add_nonneg
      (by unfold A; positivity) (Finset.sum_nonneg fun t _ => hpos t x)
  refine (h₁.trans h₂).trans ?_
  unfold Z
  rw [integral_add (hiA.const_mul _) (integrable_finsetSum U hiR),integral_const_mul,
    integral_finsetSum U hiR]
  refine add_le_add (mul_le_mul_of_nonneg_left hΔ (by positivity)) ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hR

end RemovableSingularityLean.StableRemoval

/-!
# Transport on the good set

§7. On good paths the terminal curvature
can be charged to the energy of the translated test. The uniform
transport estimate pays for replacing the test by its initial value.
The last estimate concerns the mass of the bad set after translation.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure

variable {S k G : Set E3} {Φ : ℝ → E3 → E3} {f K Δ : E3 → ℝ}
    {T l ε D E m : ℝ}

private theorem full_turn_majorant {a b : E3 → ℝ} (hG : MeasurableSet G) (hg : G ⊆ k)
    (ha : IntegrableOn a k μ) (hb : IntegrableOn b k μ) (hb' : ∀ x, 0 ≤ b x)
    (hle : ∀ x ∈ G, a x ≤ b x) :
    (∫ x in G, a x ∂μ) ≤ ∫ x in k, b x ∂μ :=
  (setIntegral_mono_on (ha.mono_set hg) (hb.mono_set hg) hG hle).trans
    (setIntegral_mono_set hb (Eventually.of_forall hb') (Eventually.of_forall fun _ h => hg h))

private theorem full_turn_transport_sq {a b c L : ℝ} (hc : 0 ≤ c) (hl : c ≤ L) :
    a^2 * c^2 ≤ 2 * (b^2 * c^2 + L^2 * (b-a)^2) := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hl 2) (sq_nonneg (b-a))
  linarith only [h,sq_nonneg ((2*b-a)*c)]

private theorem full_turn_transfer [IsFiniteMeasure ((μ).restrict k)] {φ : E3 → E3}
    (hk : IsCompact k) (hG : MeasurableSet G) (hg : G ⊆ k)
    (hf : ContinuousOn f k) (hK : ContinuousOn K k) (hK' : ∀ x, 0 ≤ K x)
    (hΔ : ContinuousOn Δ k) (hgΔ : ∀ x ∈ G, Δ x ≤ 1) (hgK : ∀ x ∈ G, K (φ x) ≤ l⁻¹)
    (hφ : Continuous φ) (hm : MapsTo φ k k)
    (hp : MeasurePreserving φ ((μ).restrict k) ((μ).restrict k))
    (hE : (∫ x in k, f x^2 * K x^2 ∂μ) ≤ E)
    (hA : (∫ x in k, f x^2 * min 1 (Δ x)^2 ∂μ) ≤ D)
    (hD : (∫ x in k, (f (φ x) - f x)^2 ∂μ) ≤ D)
    (hB : (∫ x in k \ G, f x^2 ∂μ) ≤ m) :
    (∫ x in G, f x^2 * Δ x^2 ∂μ) ≤ D ∧
    (∫ x in G, (f (φ x) - f x)^2 ∂μ) ≤ D ∧
    (∫ x in G, f x^2 * K (φ x)^2 ∂μ) ≤ 2 * (E + (l⁻¹)^2 * D) ∧
    (∫ x in k \ G, f (φ x)^2 ∂μ) ≤ 2 * (m + D) := by
  have hf' : ContinuousOn (fun x => f (φ x)) k := hf.comp hφ.continuousOn hm
  have hiD : IntegrableOn (fun x => (f (φ x) - f x)^2) k μ :=
    full_turn_integrable hk ((hf'.sub hf).pow 2)
  have hiE : IntegrableOn (fun x => f x^2 * K x^2) k μ :=
    full_turn_integrable hk ((hf.pow 2).mul (hK.pow 2))
  have hiA : IntegrableOn (fun x => f x^2 * min 1 (Δ x)^2) k μ :=
    full_turn_integrable hk ((hf.pow 2).mul (((continuousOn_const (c := (1:ℝ))).inf hΔ).pow 2))
  refine ⟨?_,?_,?_,?_⟩
  · have hi : IntegrableOn (fun x => f x^2 * Δ x^2) k μ :=
      full_turn_integrable hk ((hf.pow 2).mul (hΔ.pow 2))
    refine le_trans (full_turn_majorant hG hg hi hiA (fun x => by positivity) ?_) hA
    intro x hx
    rw [min_eq_right (hgΔ x hx)]
  · exact (setIntegral_mono_set hiD (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => hg h)).trans hD
  · have hi : IntegrableOn (fun x => f x^2 * K (φ x)^2) k μ :=
      full_turn_integrable hk ((hf.pow 2).mul ((hK.comp hφ.continuousOn hm).pow 2))
    obtain ⟨hi',he⟩ := full_turn_swap hp hiE
    have hiQ : IntegrableOn
        (fun x => 2 * (f (φ x)^2 * K (φ x)^2 + (l⁻¹)^2 * (f (φ x)-f x)^2)) k μ :=
      (hi'.add (hiD.const_mul _)).const_mul _
    refine (full_turn_majorant hG hg hi hiQ (fun x => by positivity)
      (fun x hx => full_turn_transport_sq (hK' _) (hgK x hx))).trans ?_
    have hi'' : IntegrableOn (fun x => f (φ x)^2 * K (φ x)^2) k μ := hi'
    rw [integral_const_mul,integral_add hi'' (hiD.const_mul _),integral_const_mul,he]
    exact mul_le_mul_of_nonneg_left (add_le_add hE
      (mul_le_mul_of_nonneg_left hD (sq_nonneg _))) zero_le_two
  have hbk : k \ G ⊆ k := sdiff_subset
  have hi := (full_turn_integrable hk (hf.pow 2)).mono_set hbk
  have hi' := hiD.mono_set hbk
  have htr := (setIntegral_mono_set hiD (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => hbk h)).trans hD
  have hiQ : IntegrableOn (fun x => 2 * (f x^2 + (f (φ x)-f x)^2)) (k \ G) μ :=
    (hi.add hi').const_mul _
  refine (setIntegral_mono_on ((full_turn_integrable hk (hf'.pow 2)).mono_set hbk)
    hiQ (hk.measurableSet.diff hG) ?_).trans ?_
  · intro x _
    change f (φ x)^2 ≤ 2 * (f x^2 + (f (φ x)-f x)^2)
    linarith only [sq_nonneg (2*f x-f (φ x))]
  have hi₀ : IntegrableOn (fun x => f x^2) (k \ G) μ := hi
  rw [integral_const_mul,integral_add hi₀ hi']
  exact mul_le_mul_of_nonneg_left (add_le_add hB htr) zero_le_two

/-- Both transport estimates are uniform in time for the fixed threshold
l. The term m controls the mass of the complement before transport. -/
theorem full_turn_good_transport (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E3) 1 \ {(0 : E3)}))
    (hk : IsCompact k) (hks : k ⊆ S) (hf : ContinuousOn f k)
    (hc : Continuous (Function.uncurry Φ)) (hm : ∀ t, MapsTo (Φ t) k k)
    (hP : ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k))
    (hl : 0 < l) (hε : ε ≤ 1)
    (hE : (∫ x in k, f x^2 * (‖x‖ * gapBaseCurvature S x)^2 ∂μ) ≤ E)
    (hA : (∫ x in k, f x^2 * min 1 (fullTurnCost S Φ T x)^2 ∂μ) ≤ D)
    (hD : ∀ t ∈ Icc 0 T, (∫ x in k, (f (Φ t x) - f x)^2 ∂μ) ≤ D)
    (hB : (∫ x in k \ fullTurnGood S k Φ T l ε, f x^2 ∂μ) ≤ m) :
    let G := fullTurnGood S k Φ T l ε
    ∀ t ∈ Icc 0 T,
      (∫ x in G, f x^2 * fullTurnCost S Φ T x^2 ∂μ) ≤ D ∧
      (∫ x in G, (f (Φ t x)-f x)^2 ∂μ) ≤ D ∧
      (∫ x in G, f x^2 * (‖Φ t x‖ * gapBaseCurvature S (Φ t x))^2 ∂μ) ≤
        2 * (E + (l⁻¹)^2 * D) ∧
      (∫ x in k \ G, f (Φ t x)^2 ∂μ) ≤ 2 * (m + D) := by
  intro G t ht
  have h₀ (x) (hx : x ∈ k) : x ≠ 0 := (hp.1 (hks hx)).2
  have := full_turn_finite_radial hs hk hks (fun h => h₀ _ h rfl)
  let K := fun x => ‖x‖ * gapBaseCurvature S x
  have hK : ContinuousOn K k := continuous_norm.continuousOn.mul
    ((continuousOn_gapBaseCurvature hs).mono hks)
  refine full_turn_transfer hk (full_turn_good_measurable hs hp hk hks hc hm T l ε)
    (fun _ hx => hx.1) hf hK (fun _ => mul_nonneg (norm_nonneg _) (gapBaseCurvature_nonneg _ _))
    (full_turn_cost_continuous hs hk hks hc hm T) (fun _ hx => hx.2.1.le.trans hε) ?_
    (hc.comp (continuous_const.prodMk continuous_id)) (hm t) (hP t) hE hA (hD t ht) hB
  intro x hx
  exact full_turn_curvature (hks (hm t hx.1)) (h₀ _ (hm t hx.1)) hl (hx.2.2 t ht)

end RemovableSingularityLean.StableRemoval
