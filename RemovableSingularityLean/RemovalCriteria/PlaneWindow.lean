/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.PlaneTest
import RemovableSingularityLean.Foundations.Localization
import RemovableSingularityLean.LocalGeometry.ChartEnergy
import RemovableSingularityLean.LocalGeometry.ChartFlat
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Finiteness and the localized plane integral for C¹ images
§1.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter Manifold MeasureTheory LocalGeometry
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

private theorem finite_area_chart_patch {A : Set E3} {y n : E3} {f : E3 → ℝ}
    (hy : y ∈ A) (hf : defines_surface_at 1 f A y) (hn : ‖n‖ = 1)
    (hD : ∀ v, fderiv ℝ f y v = 0 → ⟪n, v⟫ = 0) :
    ∃ U ∈ 𝓝 y, surfaceMeasure E3 (A ∩ U) < ⊤ := by
  let P := (ℝ ∙ n)ᗮ
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : Module.finrank ℝ P = 2 :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  let p : E3 → P := chartProject n hn
  obtain ⟨V, hV, hyV, hdist⟩ := chart_flat_comparison
    (L := ContinuousLinearMap.id ℝ E3) hf hn hD Function.injective_id one_lt_two
  let B := Metric.closedBall (p y) 2
  have hb : (μH[Module.finrank ℝ P] : Measure P) B < ⊤ :=
    (isCompact_closedBall (p y) 2).measure_lt_top
  rw [hd, Nat.cast_ofNat] at hb
  have hB : surfaceMeasure P B < ⊤ := by
    rw [surfaceMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb
  let U := V ∩ Metric.ball y 1
  have hsub : A ∩ U ⊆ A ∩ V := fun x hx => ⟨hx.1, hx.2.1⟩
  have him : p '' (A ∩ U) ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    have hh : dist (p x) (p y) ≤ 2 * dist x y := (hdist x (hsub hx) y ⟨hy, hyV⟩).1
    exact Metric.mem_closedBall.mpr (hh.trans (mul_le_of_le_one_right zero_le_two
      (Metric.mem_ball.mp hx.2.2).le))
  have hle := chart_area_le_dist (s := A ∩ U) (f := id) (g := p) zero_le_two
    (fun z hz w hw => (hdist z (hsub hz) w (hsub hw)).2)
  rw [image_id] at hle
  exact ⟨U, inter_mem (hV.mem_nhds hyV) (Metric.ball_mem_nhds _ zero_lt_one),
    hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      ((measure_mono him).trans_lt hB))⟩

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}
  {S V W K : Set N}

/-- Every compact part of a regular C¹ surface has finite normalized area. -/
theorem finite_area_of_compact_c1
    (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x)
    (hk : IsCompact K) (hks : K ⊆ S) : surfaceMeasure N K < ⊤ := by
  apply hk.measure_lt_top_of_nhdsWithin
  intro x hx
  let e := chartAt E3 x
  have hm : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have he := contMDiffOn_of_mem_maximalAtlas hm
  have hi := contMDiffOn_symm_of_mem_maximalAtlas hm
  have hx' : x ∈ e.source := mem_chart_source E3 x
  have hy := e.map_source hx'
  let A := e '' (S ∩ e.source)
  have hyA : e x ∈ A := ⟨x, ⟨hks hx, hx'⟩, rfl⟩
  obtain ⟨f, hf⟩ := hs x (hks hx)
  have hfe : defines_surface_at 1 f S (e.symm (e x)) := by rwa [e.left_inv hx']
  have hg := defines_surface_at_chart he hi hy hfe
  obtain ⟨ν, hn, ho⟩ := hg.exists_unit_normal
  let n := NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x) ν
  have hn' : ‖n‖ = 1 := norm_tangentSpace_vectorSpace.symm.trans hn
  have hD (v : E3) (hv : fderiv ℝ (f ∘ e.symm) (e x) v = 0) : ⟪n, v⟫ = 0 := by
    apply (ho v).mp
    rw [mfderiv_eq_fderiv]
    exact hv
  obtain ⟨U, hu, hU⟩ := finite_area_chart_patch hyA hg hn' hD
  obtain ⟨D, hd, hyd, harea⟩ := chart_area_local he hi hy hn' hg hD one_lt_two
  let T := A ∩ (U ∩ D)
  refine ⟨e.symm '' T, ?_, ?_⟩
  · have hh := (e.continuousAt hx').preimage_mem_nhds (inter_mem hu (hd.mem_nhds hyd))
    refine mem_of_superset (inter_mem_nhdsWithin K (inter_mem (e.open_source.mem_nhds hx') hh)) ?_
    rintro z ⟨hz, hz', hzt⟩
    exact ⟨e z, ⟨⟨z, ⟨hks hz, hz'⟩, rfl⟩, hzt⟩, e.left_inv hz'⟩
  · have ht : T ⊆ A ∩ U := fun _ hz => ⟨hz.1, hz.2.1⟩
    refine (harea T (fun _ hz => ⟨hz.1, hz.2.2⟩)).1.trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono ht).trans_lt hU))

omit [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N] in
/-- The area density is continuous on the C¹ surface, independently of
the pointwise choices of equations and signs. -/
theorem continuous_planeDensityC1 (hg : elliptic_integrand G)
    (h : extends_plane_integrand G F)
    (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x) :
    ContinuousOn (planeDensityC1 hs F) S := by
  let d := planeDensityC1 hs F
  intro x hx
  let e := chartAt E3 x
  have hm : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have he := contMDiffOn_of_mem_maximalAtlas hm
  have hi := contMDiffOn_symm_of_mem_maximalAtlas hm
  have hx' : x ∈ e.source := mem_chart_source E3 x
  let A := e '' (S ∩ e.source) ∩ e.target
  have hd : ∀ y ∈ S ∩ e.symm '' e.target, surface_density G S y (d y) :=
    fun _ hy => (h.surface_density_iff_of_c1 hs hy.1).mpr rfl
  obtain ⟨n, D, hn, hD, hJ⟩ := exists_chart_density he hi hg (Subset.refl _) hd
  let J := fun y => chartWeight e y * ‖chartNormal e y (n y)‖
  have hp (y : E3) (hy : y ∈ A) : J y ≠ 0 := by
    refine mul_ne_zero (chartWeight_pos he hi hy.2).ne' (norm_ne_zero_iff.mpr fun hz => ?_)
    exact norm_ne_zero_iff.mp ((hn _ hy).1.trans_ne one_ne_zero)
      ((chartNormal_bijective he hi hy.2).1 (hz.trans (map_zero _).symm))
  have hq : ContinuousOn (d ∘ e.symm) A := by
    refine (hD.div hJ hp).congr ?_
    intro y hy
    rw [Pi.div_apply, (hn y hy).2.2.1, mul_div_cancel_left₀ _ (hp y hy)]
    rfl
  have hm' : MapsTo e (S ∩ e.source) A :=
    fun _ hy => ⟨mem_image_of_mem e hy, e.map_source hy.2⟩
  have hc : ContinuousOn d (S ∩ e.source) := by
    refine (hq.comp (e.continuousOn.mono inter_subset_right) hm').congr ?_
    intro y hy
    simp only [Function.comp_apply, e.left_inv hy.2]
  exact (hc x ⟨hx,hx'⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin S
    (e.open_source.mem_nhds hx'))

/-- Local integrability follows from the geometry before testing any derivative. -/
theorem integrable_planeDensityC1 (hg : elliptic_integrand G)
    (h : extends_plane_integrand G F)
    (hs : ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 1 f S x)
    (hk : IsCompact K) (hks : K ⊆ S) :
    IntegrableOn (planeDensityC1 hs F) K (surfaceMeasure N) := by
  have hc := (continuous_planeDensityC1 hg h hs).mono hks
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc
  have hμ := finite_area_of_compact_c1 hs hk hks
  have hi : IntegrableOn (fun _ => C) K (surfaceMeasure N) := integrableOn_const hμ.ne
  exact Integrable.mono' hi (hc.aestronglyMeasurable hk.measurableSet)
    ((ae_restrict_mem hk.measurableSet).mono hC)

/-- Properness ensures the compactness required above on every time
slice throughout the given common interval. The domain may be disconnected. -/
theorem automatic_plane_window
    (hg : elliptic_integrand G) (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S V)
    {X : (x : N) → TangentSpace I₃ x}
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hsub : closure {x | X x ≠ 0} ⊆ W)
    {ε t : ℝ} {Φ : ℝ → N → N}
    (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (ht : t ∈ Ioo (-ε) ε) :
    let T := Φ t '' S
    let d := planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F
    IsCompact (T ∩ closure W) ∧ surfaceMeasure N (T ∩ closure W) < ⊤ ∧
      MeasurableSet (T ∩ W) ∧ IntegrableOn d (T ∩ W) (surfaceMeasure N) ∧
      has_energy G T W (∫ y in T ∩ W, d y ∂(surfaceMeasure N)) := by
  intro T d
  have htS := hs.c1_flow_image hx h₀ hf hc ht
  have hkT : IsCompact (T ∩ closure W) := by
    unfold T
    rw [variation_flow_inter hx h₀ hf (hsub.trans subset_closure) ht]
    exact (hp.isCompact_inter hk hw).image (hc _ ht).continuous
  have hm : MeasurableSet (T ∩ W) := by
    have he : T ∩ W = (T ∩ closure W) ∩ W :=
      Subset.antisymm (fun _ hz => ⟨⟨hz.1, subset_closure hz.2⟩, hz.2⟩)
        (fun _ hz => ⟨hz.1.1, hz.2⟩)
    rw [he]
    exact hkT.measurableSet.inter ho.measurableSet
  have hi : IntegrableOn d (T ∩ W) (surfaceMeasure N) :=
    (integrable_planeDensityC1 hg h htS hkT inter_subset_left).mono_set
      (inter_subset_inter_right _ subset_closure)
  exact ⟨hkT, finite_area_of_compact_c1 htS hkT inter_subset_left, hm, hi,
    (h.has_energy_iff_flow hs hx h₀ hf hc ht).mpr ⟨hm, hi, rfl⟩⟩

/-- An energy germ for every admissible window and compactly supported C¹ field.
The displayed integral fixes the value on the whole time interval. -/
theorem plane_flow_energy_exists
    (hg : elliptic_integrand G) (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S V)
    {X : (x : N) → TangentSpace I₃ x}
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ V)
    (hsub : closure {x | X x ≠ 0} ⊆ W) :
    ∃ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε ∧
      ∃ (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
        (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (e : ℝ → ℝ),
        ∀ t, ∀ ht : t ∈ Ioo (-ε) ε,
          e t = ∫ y in Φ t '' S ∩ W, planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F y
            ∂(surfaceMeasure N) ∧ has_energy G (Φ t '' S) W (e t) := by
  have hK := hk.of_isClosed_subset isClosed_closure (hsub.trans subset_closure)
  obtain ⟨ε, Φ, hε, h₀, hf, hc⟩ := plane_global_flow hx hK
  let I := Ioo (-ε) ε
  let E : I → ℝ := fun t => ∫ y in Φ t '' S ∩ W,
    planeDensityC1 (hs.c1_flow_image hx h₀ hf hc t.2) F y ∂(surfaceMeasure N)
  obtain ⟨e, he⟩ := Subtype.val_injective.surjective_comp_right E
  refine ⟨ε, Φ, hε, h₀, hf, hc, e, ?_⟩
  intro t ht
  have heq : e t = E ⟨t, ht⟩ := congrFun he ⟨t, ht⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (automatic_plane_window hg h hs hp hx ho hk hw hsub h₀ hf hc ht).2.2.2.2

/-- At the root hypotheses the sole test on the actual plane energy is
the vanishing of its derivative. No measurability or finiteness hypothesis
on either the original or the deformed surface occurs on the right. -/
theorem stationary_iff_plane_derivative
    (hg : elliptic_integrand G) (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S V) :
    stationary G S V ↔
      ∀ (X : (x : N) → TangentSpace I₃ x)
        (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x))),
        ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
          closure {x | X x ≠ 0} ⊆ W →
          ∀ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε →
            ∀ (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
              (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (e : ℝ → ℝ),
              (∀ t, ∀ ht : t ∈ Ioo (-ε) ε,
                e t = ∫ y in Φ t '' S ∩ W, planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F y
                  ∂(surfaceMeasure N)) → HasDerivAt e 0 0 := by
  constructor
  · intro hv X hx W ho hk hw hsub ε Φ hε h₀ hf hc e he
    apply hv.hasDerivAt_zero hg hx ho hk hw hsub hε h₀ hf
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht
    rw [he t ht]
    exact (automatic_plane_window hg h hs hp hx ho hk hw hsub h₀ hf hc ht).2.2.2.2
  · intro hv X hx W ho hk hw hsub
    obtain ⟨ε, Φ, hε, h₀, hf, hc, e, he⟩ :=
      plane_flow_energy_exists hg h hs hp hx ho hk hw hsub
    exact ⟨ε, Φ, e, hε, h₀, hf, fun t ht => (he t ht).2,
      hv X hx W ho hk hw hsub ε Φ hε h₀ hf hc e (fun t ht => (he t ht).1)⟩

/-- It is equivalent to test a single window and a single actual flow
energy for each compactly supported C¹ field in the given open set. -/
theorem stationary_iff_one_window
    (hg : elliptic_integrand G) (h : extends_plane_integrand G F)
    (hs : embedded_surface S) (hp : proper_in S V) (hv : IsOpen V) :
    stationary G S V ↔
      ∀ (X : (x : N) → TangentSpace I₃ x)
        (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x))),
        IsCompact (closure {x | X x ≠ 0}) → closure {x | X x ≠ 0} ⊆ V →
        ∃ W : Set N, IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ V ∧
          closure {x | X x ≠ 0} ⊆ W ∧
          ∃ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε ∧
            ∃ (h₀ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
              (hc : ∀ s ∈ Ioo (-ε) ε, ContMDiff I₃ I₃ 1 (Φ s)) (e : ℝ → ℝ),
              (∀ t, ∀ ht : t ∈ Ioo (-ε) ε,
                e t = ∫ y in Φ t '' S ∩ W, planeDensityC1 (hs.c1_flow_image hx h₀ hf hc ht) F y
                  ∂(surfaceMeasure N)) ∧ HasDerivAt e 0 0 := by
  constructor
  · intro hstat X hx hk hV
    have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
    obtain ⟨W, ho, hsub, hw, hkw⟩ := exists_open_between_and_isCompact_closure hk hv hV
    obtain ⟨ε, Φ, hε, h₀, hf, hc, e, he⟩ :=
      plane_flow_energy_exists hg h hs hp hx ho hkw hw hsub
    have hd := (stationary_iff_plane_derivative hg h hs hp).mp hstat
      X hx W ho hkw hw hsub ε Φ hε h₀ hf hc e (fun t ht => (he t ht).1)
    exact ⟨W, ho, hkw, hw, hsub, ε, Φ, hε, h₀, hf, hc, e, fun t ht => (he t ht).1, hd⟩
  · intro ht X hx W ho hk hw hsub
    obtain ⟨D, hoD, hkD, hD, hsubD, ε, Φ, hε, h₀, hf, hc, e, he, hd⟩ :=
      ht X hx (hk.of_isClosed_subset isClosed_closure (hsub.trans subset_closure))
        (hsub.trans (subset_closure.trans hw))
    have hE (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : has_energy G (Φ t '' S) D (e t) := by
      rw [he t ht]
      exact (automatic_plane_window hg h hs hp hx hoD hkD hD hsubD h₀ hf hc ht).2.2.2.2
    have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have he₀ := hE 0 hz
    obtain ⟨a, ha⟩ : ∃ a : ℝ, has_energy G (Φ 0 '' S) W a :=
      ⟨_, (automatic_plane_window hg h hs hp hx ho hk hw hsub h₀ hf hc hz).2.2.2.2⟩
    rw [h₀, image_id] at he₀ ha
    refine ⟨ε, Φ, (fun t => e t + (a - e 0)), hε, h₀, hf, ?_, hd.add_const _⟩
    intro t htt
    obtain ⟨b, hb⟩ : ∃ b : ℝ, has_energy G (Φ t '' S) W b :=
      ⟨_, (automatic_plane_window hg h hs hp hx ho hk hw hsub h₀ hf hc htt).2.2.2.2⟩
    have hdiff := variation_energy_increment hg hx h₀ hf htt
      hoD.measurableSet ho.measurableSet hsubD hsub he₀ ha (hE t htt) hb
    have heq : e t + (a - e 0) = b := by
      rw [← add_sub_assoc, add_comm, add_sub_assoc, hdiff, add_sub_cancel]
    change has_energy G (Φ t '' S) W (e t + (a - e 0))
    rwa [heq]

end RemovableSingularityLean.RemovalCriteria
