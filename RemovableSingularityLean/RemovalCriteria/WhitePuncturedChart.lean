/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartScaleStationary
public import RemovableSingularityLean.LocalGeometry.ChartEllipticity
public import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import RemovableSingularityLean.Foundations.Localization
import RemovableSingularityLean.Foundations.Flow
import Mathlib.Tactic.NormNum

/-!
# A common punctured chart for both removal criteria

§1 and §2. At all sufficiently small scales first and
second variation tests restrict to the same ball, with no change of
integrand between the tests. The ellipticity parameter is uniform.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})

private theorem test_restrict_ball {F : E3 → E3 → ℝ} {M V : Set E3}
    {test : (ℝ → ℝ) → Prop}
    (h : variation_test (N := E3) F M V test) (hp : P₀ ⊆ V) :
    variation_test (N := E3) F (M ∩ B) P₀ test := by
  intro X hx W ho hc hw hs
  obtain ⟨ε, Φ, E, hε, hΦ, hflow, he, ht⟩ := h X hx W ho hc (hw.trans hp) hs
  refine ⟨ε, Φ, E, hε, hΦ, hflow, ?_, ht⟩
  intro t htime
  apply (he t htime).congr_surface
  have heq : Φ t '' M ∩ W = Φ t '' (M ∩ B) ∩ W := by
    rw [variation_flow_inter hx hΦ hflow hs htime, variation_flow_inter hx hΦ hflow hs htime,
      inter_assoc, inter_eq_self_of_subset_right (show W ⊆ B from
        fun _ hy => (hw (subset_closure hy)).1)]
  intro y hy
  filter_upwards [ho.mem_nhds hy] with z hz
  exact ⟨fun h => (show z ∈ Φ t '' (M ∩ B) ∩ W from heq ▸ ⟨h, hz⟩).1,
    fun h => (show z ∈ Φ t '' M ∩ W from heq.symm ▸ ⟨h, hz⟩).1⟩

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N} {t : ℝ}

local notation "a" => (fun y : E3 => e p + t • y)
local notation "T" => ((a ⁻¹' (e '' (S ⊓ e.source))) ⊓ B : Set E3)

omit [ChartedSpace E3 N] [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
    [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N] in
private theorem chart_proper (hp : proper_in S (Ω \ {p})) (he : p ∈ e.source)
    (hA : P₀ ⊆ a ⁻¹' (e '' (e.source ∩ (Ω \ {p})))) :
    proper_in T P₀ := by
  constructor
  · rintro y ⟨⟨w, hw, hw'⟩, hy⟩
    refine ⟨hy, ?_⟩
    rintro (rfl : y = 0)
    exact (hp.1 hw.1).2 (e.injOn hw.2 he (by simpa using hw'))
  · rintro y ⟨hcl, hy⟩
    obtain ⟨w, hw, hw'⟩ := hA hy
    have hmem : a y ∈ e.target := hw' ▸ e.map_source hw.1
    have hc : ContinuousAt (e.symm ∘ a) y :=
      (e.continuousAt_symm hmem).comp (f := a) (by fun_prop)
    have hmap : MapsTo (e.symm ∘ a) T S := by
      rintro z ⟨⟨v, hv, hv'⟩, _⟩
      change e.symm (a z) ∈ S
      rw [← hv', e.left_inv hv.2]
      exact hv.1
    have h : e.symm (a y) ∈ closure S :=
      closure_mono hmap.image_subset (mem_closure_image hc hcl)
    rw [← hw', e.left_inv hw.1] at h
    exact ⟨⟨w, ⟨hp.2 ⟨h, hw.2⟩, hw.1⟩, hw'⟩, hy.1⟩

theorem white_punctured_chart {W : Set N} (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hep : p ∈ e.source) (ho : IsOpen W) (hw : p ∈ W) (hW : W ⊆ Ω)
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (hstat : stationary G S (Ω \ {p})) :
    ∃ (r l : ℝ), 0 < r ∧ 0 < l ∧ l ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      let α := fun y : E3 => e p + t • y
      let M := (α ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      embedded_surface M ∧ proper_in M P₀ ∧ stationary F M P₀ ∧
      (stable G S (W \ {p}) → stable F M P₀) ∧
      ∀ y ∈ K,
        (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
        (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
        ∀ n : E3, ‖n‖ = 1 →
          (l ≤ F y n ∧ F y n ≤ l⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n l⁻¹ ∧
          ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w := by
  have hn := e.image_mem_nhds hep (Filter.inter_mem (e.open_source.mem_nhds hep) (ho.mem_nhds hw))
  obtain ⟨b, hb, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have htarget : closedBall (e p) b ⊆ e.target := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hsub hz
    exact e.map_source hu.1
  obtain ⟨l, hl, hl1, _, hell⟩ := chartScale_ellipticity he hG
    (isCompact_closedBall _ _) htarget one_pos
  refine ⟨min b 1, l, lt_min hb one_pos, hl, hl1, ?_⟩
  intro t ht htr α M F
  obtain ⟨htb, ht1⟩ := le_min_iff.mp htr
  have heq (y : E3) (hy : y ∈ K) : α y ∈ closedBall (e p) b := by
    change e p + t • y ∈ closedBall (e p) b
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hy)).trans htb
  have hV : P₀ ⊆ α ⁻¹' (e '' (e.source ∩ (W \ {p}))) := by
    intro y hy
    obtain ⟨w, hw', hw''⟩ := hsub (heq y (ball_subset_closedBall hy.1))
    refine ⟨w, ⟨hw'.1, hw'.2, ?_⟩, hw''⟩
    rintro (rfl : w = p)
    have hty : t • y = 0 := add_left_cancel (hw''.symm.trans (add_zero _).symm)
    exact hy.2 ((smul_eq_zero.mp hty).resolve_left ht.ne')
  have hΩ : P₀ ⊆ α ⁻¹' (e '' (e.source ∩ (Ω \ {p}))) := by
    rintro y hy
    obtain ⟨w, hw', hw''⟩ := hV hy
    exact ⟨w, ⟨hw'.1, hW hw'.2.1, hw'.2.2⟩, hw''⟩
  have hproper := chart_proper hp hep hΩ
  have hM : embedded_surface (e '' (S ∩ e.source)) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨f, hf⟩ := hs w hw.1
    exact ⟨_, defines_surface_at_chart (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) (e.map_source hw.2)
      (show defines_surface_at 2 f S (e.symm (e w)) by rwa [e.left_inv hw.2])⟩
  refine ⟨(embedded_surface_dilation (p := e p) ht hM).inter_open isOpen_ball,
    hproper, test_restrict_ball (chartScale_stationary he hG hstat (e p) ht) hΩ,
    fun h => test_restrict_ball (chartScale_stable he hG h (e p) ht) hV, ?_⟩
  intro y hy
  exact hell (e p) t ⟨ht.le, ht1⟩ y (heq y hy)

end RemovableSingularityLean.RemovalCriteria
