/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CriticalChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The local normal and the shape operator

§2 and §3. In a normal graph chart the acceleration
coefficients of the chart represent the derivative of the unit normal.
The sign can be fixed independently at any one point of the surface.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {x n : E3} {φ : Plane → E3}

/-- Normalize the gradient of a defining equation along the chart.
The equation need not be defined by distance. -/
theorem normal_chart.local_normal (h : normal_chart S x n φ) (hs : embedded_surface S) :
    ∃ ν : Plane → E3, ContDiffAt ℝ 1 ν 0 ∧
      (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧
      ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0 := by
  obtain ⟨_, h0, hc, hm, _⟩ := h
  obtain ⟨f, hf⟩ := hs x (h0 ▸ hm.self_of_nhds)
  have hc' : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  have hg : ContDiffAt ℝ 1 (gradient f) x := by
    exact (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hc'.fderiv_right (m := 1) (by norm_num))
  have hg' : gradient f x ≠ 0 := by
    intro he
    apply (strict_surface_equation hf).2
    exact ContinuousLinearMap.ext fun v => by rw [← inner_gradient_left, he, inner_zero_left,
      zero_apply]
  let m := gradient f ∘ φ
  have hmc : ContDiffAt ℝ 1 m 0 :=
    (show ContDiffAt ℝ 1 (gradient f) (φ 0) by rw [h0]; exact hg).comp 0
      (hc.of_le (by norm_num))
  have hne : m 0 ≠ 0 := by simpa only [m, Function.comp_apply, h0] using hg'
  refine ⟨normalize ∘ m, ?_, ?_, ?_⟩
  · exact ((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id
      |>.comp 0 hmc
  · exact (hmc.continuousAt.eventually_ne hne).mono fun _ hv => norm_normalize hv
  · have ht := hc.continuousAt.tendsto
    rw [h0] at ht
    have he : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
      (hm.and (ht.eventually hf.2.2)).mono fun _ hh => hh.2.mp hh.1
    filter_upwards [he.fderiv (𝕜 := ℝ), hc.eventually (by norm_num),
      ht.eventually (hc'.eventually (by norm_num))] with y hy hc₁ hc₂ v
    rw [fderiv_comp _ (hc₂.differentiableAt (by norm_num))
      (hc₁.differentiableAt (by norm_num)), fderiv_const_apply] at hy
    have hzero : fderiv ℝ f (φ y) (fderiv ℝ φ y v) = 0 := DFunLike.congr_fun hy v
    change ⟪‖gradient f (φ y)‖⁻¹ • gradient f (φ y), fderiv ℝ φ y v⟫ = 0
    rw [real_inner_smul_left, inner_gradient_left, hzero, mul_zero]

/-- At the center of the graph the two possible choices of unit
normal differ by sign. -/
theorem normal_chart.unit_normal_sign (h : normal_chart S x n φ)
    {m : E3} (hm : ‖m‖ = 1) (ht : ∀ v, ⟪m, fderiv ℝ φ 0 v⟫ = 0) :
    m = n ∨ m = -n := by
  obtain ⟨hn, _, _, _, _, ⟨i, hi, he⟩, _⟩ := h
  let a := ⟪n, m⟫
  have hp : ⟪n, m - a • n⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    exact sub_self _
  obtain ⟨v, hv⟩ := (he _).mp hp
  have hzero : m = a • n := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, real_inner_smul_left, hp, mul_zero, sub_zero, ← hv, ← hi]
    exact ht _
  have ha : |a| = 1 := by
    rw [hzero, norm_smul, hn, Real.norm_eq_abs, mul_one] at hm
    exact hm
  rcases eq_or_eq_neg_of_abs_eq ha with h | h
  · exact .inl (by rw [hzero, h, one_smul])
  · exact .inr (by rw [hzero, h, neg_one_smul])

/-- Extend the prescribed normal, with only a local choice of sign. -/
theorem normal_chart.oriented_normal (h : normal_chart S x n φ) (hs : embedded_surface S) :
    ∃ ν : Plane → E3, ν 0 = n ∧ ContDiffAt ℝ 1 ν 0 ∧
      (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧
      ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0 := by
  obtain ⟨m, hc, hm, ht⟩ := h.local_normal hs
  rcases h.unit_normal_sign hm.self_of_nhds ht.self_of_nhds with he | he
  · exact ⟨m, he, hc, hm, ht⟩
  · refine ⟨-m, by rw [Pi.neg_apply, he, neg_neg], hc.neg, ?_, ?_⟩
    · exact hm.mono fun y hy => by rw [Pi.neg_apply, norm_neg, hy]
    · exact ht.mono fun y hy v => by rw [Pi.neg_apply, inner_neg_left, hy v, neg_zero]

/-- The derivative of the moving normal represents the shape operator
with the convention A = dn. -/
theorem normal_chart.shape_identity (h : normal_chart S x n φ)
    {ν : Plane → E3} (h0 : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (v w : Plane) :
    fderiv ℝ (fderiv ℝ φ) 0 v w = (-⟪fderiv ℝ ν 0 v, fderiv ℝ φ 0 w⟫) • n := by
  obtain ⟨hn, _, hc, _, _, _, hh⟩ := h
  have hn' : ‖ν 0‖ = 1 := h0.symm ▸ hn
  have hz : ∃ t : ℝ, fderiv ℝ (fderiv ℝ φ) 0 v w = t • ν 0 := h0.symm ▸ hh v w
  rw [← h0]
  exact RemovalCriteria.normal_chart_second_derivative hc hd hn' (ht.mono fun _ hy => hy w) hz

/-- The normal graph can be used with the other normal without
changing the map of the parameter plane. -/
theorem normal_chart.neg (h : normal_chart S x n φ) : normal_chart S x (-n) φ := by
  obtain ⟨hn, h0, hc, hm, he, ⟨i, hi, ht⟩, hh⟩ := h
  refine ⟨(norm_neg _).trans hn, h0, hc, hm, he, ⟨i, hi, fun v => ?_⟩, fun v w => ?_⟩
  · rw [inner_neg_left, neg_eq_zero]
    exact ht v
  · obtain ⟨t, h⟩ := hh v w
    exact ⟨-t, by rw [h, neg_smul, smul_neg, neg_neg]⟩

/-- Identify a critical point of the restriction in terms of the two
possible tangencies, independently of the local choice of sign. -/
theorem normal_chart.critical_iff_normal (h : normal_chart S x n φ)
    {p : E3} {R : ℝ} {u : E3 → ℝ} (hs : embedded_surface S)
    (hx : x ∈ S ∩ closedBall p R) (hu : DifferentiableAt ℝ u x)
    (hg : gradient u x ≠ 0) :
    x ∈ surface_critical S p R u ↔
      normalize (gradient u x) = n ∨ normalize (gradient u x) = -n := by
  rw [h.critical_iff hs hx hu]
  obtain ⟨hn, h0, hc, _, _, ⟨i, hi, he⟩, _⟩ := h
  have ht (w) : ⟪n, fderiv ℝ φ 0 w⟫ = 0 := (he _).mpr ⟨w, (hi w).symm⟩
  have hinj : Function.Injective (fderiv ℝ φ 0) :=
    fun v w hvw => i.injective ((hi v).symm.trans (hvw.trans (hi w)))
  have hh := critical_height_iff_tangency (by simp [E3]) (h0.symm ▸ hu)
    (hc.differentiableAt (by norm_num)) hinj hn ht (h0.symm ▸ hg)
  rwa [h0] at hh

/-- At a critical point choose the graph normal and a C¹ extension
pointing toward the normalized height gradient. -/
theorem critical_oriented_chart {p : E3} {R : ℝ} {u : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ surface_critical S p R u)
    (hu : DifferentiableAt ℝ u x) (hg : gradient u x ≠ 0) :
    ∃ (φ : Plane → E3) (ν : Plane → E3),
      normal_chart S x (normalize (gradient u x)) φ ∧ ν 0 = normalize (gradient u x) ∧
      ContDiffAt ℝ 1 ν 0 ∧ (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧
      ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0 := by
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx.1.1
  have hh : normal_chart S x (normalize (gradient u x)) φ := by
    rcases (h.critical_iff_normal hs hx.1 hu hg).mp hx with he | he
    · exact he.symm ▸ h
    · rw [he]
      exact h.neg
  obtain ⟨ν, hν⟩ := hh.oriented_normal hs
  exact ⟨φ, ν, hh, hν⟩

end RemovableSingularityLean.FiniteGenus
