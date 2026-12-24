/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Flow
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Transport of local variations through a smooth chart

§2. Lift a compactly supported C¹ test field by the inverse
differential and extend by zero. Conjugate the resulting flow throughout
its common time interval. A localized change of variables for energy
then applies to every deformed image.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {e : OpenPartialHomeomorph N E3} {Ω S : Set N} {W : Set E3}
  {X : (x : N) → TangentSpace I₃ x} {Y : (y : E3) → TangentSpace I₃ y}

/-- A Euclidean test field supported compactly inside the chart lifts to
an ambient C¹ test field. On the chart, the two fields are related by
the differential of the coordinate map. -/
theorem exists_chart_variation_field
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun y => TotalSpace.mk' E3 y (Y y)))
    (hc : IsCompact (closure W)) (hw : closure W ⊆ e.target)
    (hs : closure {y | Y y ≠ 0} ⊆ W) :
    ∃ X : (x : N) → TangentSpace I₃ x,
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)) ∧
      closure {x | X x ≠ 0} ⊆ e.symm '' W ∧
      ∀ x ∈ e.source, mfderiv I₃ I₃ e x (X x) = Y (e x) := by
  classical
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hinv (x) (hx : x ∈ e.source) : (mfderiv I₃ I₃ e x).IsInvertible :=
    ⟨hd.mfderiv hx, rfl⟩
  let X : (x : N) → TangentSpace I₃ x :=
    fun x => if x ∈ e.source then VectorField.mpullback I₃ I₃ e Y x else 0
  have hxY (x) (hx : x ∈ e.source) : X x = VectorField.mpullback I₃ I₃ e Y x :=
    ite_eq_left hx
  have hK : IsCompact (closure {y | Y y ≠ 0}) :=
    hc.of_isClosed_subset isClosed_closure (hs.trans subset_closure)
  have hK' : IsCompact (e.symm '' closure {y | Y y ≠ 0}) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono (hs.trans (subset_closure.trans hw)))
  have hsX : closure {x | X x ≠ 0} ⊆ e.symm '' W := by
    refine Subset.trans (closure_minimal ?_ hK'.isClosed) (Set.image_mono hs)
    intro x hx
    by_cases h : x ∈ e.source
    · refine ⟨e x, subset_closure ?_, e.left_inv h⟩
      intro hz
      apply hx
      rw [hxY x h, VectorField.mpullback_apply, hz, map_zero]
    · exact (hx (ite_eq_right h)).elim
  refine ⟨X, ?_, hsX, fun x hx => ?_⟩
  · intro x
    by_cases h : x ∈ e.source
    · have hpb := ContMDiffAt.mpullback_vectorField_preimage (V := Y) (f := e)
        (hY (e x)) (contMDiffAt_of_mem_maximalAtlas he h) (hinv x h) (by simp)
      apply hpb.congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds h] with z hz
      rw [hxY z hz]
    · have hz : x ∉ closure {x | X x ≠ 0} :=
        fun hx => h (e.mapsTo_symm.image_subset (Set.image_mono (subset_closure.trans hw) (hsX hx)))
      have hzero : ContMDiffAt I₃ (I₃).tangent 1
          (fun z : N => TotalSpace.mk' E3 z (0 : TangentSpace I₃ z)) x :=
        Bundle.contMDiffAt_zeroSection ℝ (fun z : N => TangentSpace I₃ z)
      apply hzero.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with z hz'
      rw [show X z = 0 from Classical.byContradiction fun hn => hz' (subset_closure hn)]
  · rw [hxY x hx, VectorField.mpullback_apply, (hinv x hx).self_apply_inverse]

omit [IsManifold I₃ ∞ N] in
private theorem chart_curve {γ : ℝ → N} {s : Set ℝ}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hXY : ∀ x ∈ e.source, mfderiv I₃ I₃ e x (X x) = Y (e x))
    (hγ : IsMIntegralCurveOn γ X s) (hsrc : MapsTo γ s e.source) :
    IsMIntegralCurveOn (e ∘ γ) Y s := by
  intro t ht
  have hd := (contMDiffAt_of_mem_maximalAtlas he (hsrc ht)).mdifferentiableAt (by simp)
  apply (hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  change mfderiv I₃ I₃ e (γ t) (a • X (γ t)) = a • Y (e (γ t))
  rw [map_smul, hXY _ (hsrc ht)]

/-- Conjugate the ambient flow on the whole time interval. Outside the
chart target the Euclidean field vanishes, and the flow fixes each point. -/
theorem exists_chart_variation_flow {ε : ℝ} {Φ : ℝ → N → N}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hsX : closure {x | X x ≠ 0} ⊆ e.source)
    (hsY : closure {y | Y y ≠ 0} ⊆ e.target)
    (hXY : ∀ x ∈ e.source, mfderiv I₃ I₃ e x (X x) = Y (e x))
    (h0 : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) :
    ∃ Ψ : ℝ → E3 → E3, Ψ 0 = id ∧
      (∀ y, IsMIntegralCurveOn (fun t => Ψ t y) Y (Ioo (-ε) ε)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ T : Set N,
        Ψ t '' (e '' (T ∩ e.source)) = e '' ((Φ t '' T) ∩ e.source) := by
  classical
  let Ψ : ℝ → E3 → E3 := fun t y => if y ∈ e.target then e (Φ t (e.symm y)) else y
  have hsrc (x) (hx : x ∈ e.source) : MapsTo (fun t => Φ t x) (Ioo (-ε) ε) e.source := by
    intro t ht
    have hm : Φ t x ∈ Φ t '' (univ ∩ e.source) :=
      ⟨x, ⟨mem_univ _, hx⟩, rfl⟩
    rw [← variation_flow_inter hX h0 hf hsX ht] at hm
    exact hm.2
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · funext y
    by_cases hy : y ∈ e.target
    · exact (ite_eq_left hy).trans (by rw [h0, id_eq, e.right_inv hy]; rfl)
    · exact ite_eq_right hy
  · intro y
    by_cases hy : y ∈ e.target
    · simp only [Ψ, ite_eq_left hy]
      exact chart_curve he hXY (hf _) (hsrc _ (e.map_target hy))
    · have hz : Y y = 0 := Classical.byContradiction fun hn => hy (hsY (subset_closure hn))
      simp only [Ψ, ite_eq_right hy]
      exact (isMIntegralCurve_const hz).isMIntegralCurveOn _
  · intro t ht T
    rw [variation_flow_inter hX h0 hf hsX ht, image_image, image_image]
    apply Set.image_congr
    intro x hx
    simp only [Ψ, ite_eq_left (e.map_source hx.2), e.left_inv hx.2]

variable [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {F : E3 × E3 → ℝ}

/-- If localized energy is preserved by the chart on arbitrary surface
images, the very same time-dependent energy witnesses the variation test
in coordinates. This works for both first and second variation. -/
theorem variation_test_chart {test : (ℝ → ℝ) → Prop}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (h : variation_test G S Ω test)
    (henergy : ∀ (T : Set N) (W : Set E3) (a : ℝ), IsOpen W → IsCompact (closure W) →
      closure W ⊆ e '' (e.source ∩ Ω) → has_energy G T (e.symm '' W) a →
      has_energy (fun y v => F (y, v)) (e '' (T ∩ e.source)) W a) :
    variation_test (fun y v => F (y, v)) (e '' (S ∩ e.source)) (e '' (e.source ∩ Ω)) test := by
  intro Y hY W ho hc hw hs
  have hw' := hw
  rw [e.image_source_inter_eq'] at hw'
  have htarget : closure W ⊆ e.target := hw'.trans inter_subset_left
  have hW : W ⊆ e.target := subset_closure.trans htarget
  have hc' : IsCompact (e.symm '' closure W) :=
    hc.image_of_continuousOn (e.symm.continuousOn.mono htarget)
  have hcl : closure (e.symm '' W) ⊆ e.symm '' closure W :=
    closure_minimal (Set.image_mono subset_closure) hc'.isClosed
  have hΩ : closure (e.symm '' W) ⊆ Ω := by
    refine hcl.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hw' hy).2
  obtain ⟨X, hX, hsX, hXY⟩ := exists_chart_variation_field he hY hc htarget hs
  obtain ⟨ε, Φ, a, hε, h0, hf, ha, ht⟩ := h X hX (e.symm '' W)
    (e.isOpen_image_symm_of_subset_target ho hW)
    (hc'.of_isClosed_subset isClosed_closure hcl) hΩ hsX
  have hsrc : closure {x | X x ≠ 0} ⊆ e.source :=
    hsX.trans ((Set.image_mono hW).trans e.mapsTo_symm.image_subset)
  obtain ⟨Ψ, h0', hf', him⟩ := exists_chart_variation_flow he hX hsrc (hs.trans hW) hXY h0 hf
  refine ⟨ε, Ψ, a, hε, h0', hf', ?_, ht⟩
  intro t htime
  rw [him t htime S]
  exact henergy _ W _ ho hc hw (ha t htime)

end RemovableSingularityLean.LocalGeometry
