/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherChartDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# Projection changes on overlapping graph disks

§4. The second graph covers a relative neighborhood of
the common point. Its fixed projection therefore gives the coordinate
change on a smaller ball in the first disk. Differentiating the graph
identity controls the Jacobian and identifies the two normal lines.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Set Metric Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)

private theorem overlap_unit_normal {L : Plane →L[ℝ] E3} {n m : E3}
    (hi : Function.Injective L) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (ht : ∀ v, ⟪n, L v⟫ = 0) (hu : ∀ v, ⟪m, L v⟫ = 0) :
    (⟪n,m⟫ = 1 ∨ ⟪n,m⟫ = -1) ∧ m = ⟪n,m⟫ • n := by
  obtain ⟨v,hv⟩ := (jo_patch_range hn hi ht (m - ⟪n,m⟫ • n)).mp (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, sub_self])
  have he : m = ⟪n,m⟫ • n := by
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← hv]
    calc
      _ = ⟪m - ⟪n,m⟫ • n, L v⟫ := by rw [← hv]
      _ = _ := by rw [inner_sub_left, real_inner_smul_left, hu, ht, mul_zero, sub_zero]
  have h := congrArg norm he.symm
  rw [norm_smul, Real.norm_eq_abs, hm, hn, mul_one] at h
  exact ⟨(abs_eq zero_le_one).mp h, he⟩

private theorem overlap_det {P : Plane →L[ℝ] Plane} {L K : Plane →L[ℝ] E3}
    {Q : E3 →L[ℝ] Plane} (hq : ∀ v, Q (L v) = v) (hd : K.comp P = L) :
    0 < |P.det| := by
  have he : (Q.comp K).toLinearMap.comp P.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change Q ((K.comp P) v) = v
    rw [hd, hq]
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  exact abs_pos.mpr (right_ne_zero_of_mul_eq_one h)

/-- A common ball for the projection change of coordinates, its differential
bounds and the constant sign relating the two normal fields. -/
theorem higher_graph_overlap {S : Set E3} {X₁ X₂ N₁ N₂ : Plane → E3}
    {Q₁ Q₂ : E3 →L[ℝ] Plane} {x₁ x₂ : E3} {r₁ r₂ : ℝ} {p q : Plane}
    (hp : p ∈ B r₁) (hq : q ∈ B r₂) (he : X₁ p = X₂ q)
    (h₁ : ∀ y ∈ B r₁, ContDiffAt ℝ 2 X₁ y ∧ ContDiffAt ℝ 1 N₁ y ∧ ‖N₁ y‖ = 1 ∧
      (∀ v, ⟪N₁ y, D X₁ y v⟫ = 0) ∧ X₁ y ∈ S ∧ Q₁ (X₁ y - x₁) = y)
    (h₂ : ∀ y ∈ B r₂, ContDiffAt ℝ 2 X₂ y ∧ ContDiffAt ℝ 1 N₂ y ∧ ‖N₂ y‖ = 1 ∧
      (∀ v, ⟪N₂ y, D X₂ y v⟫ = 0) ∧ X₂ y ∈ S ∧ Q₂ (X₂ y - x₂) = y)
    (ho : X₂ '' B r₂ ∈ 𝓝[S] (X₂ q)) :
    let Φ := fun y => Q₂ (X₁ y - x₂)
    Φ p = q ∧ ∃ ρ c M ε : ℝ, 0 < ρ ∧ 0 < c ∧ 0 < M ∧ (ε = 1 ∨ ε = -1) ∧
      ball p ρ ⊆ B r₁ ∧ MapsTo Φ (ball p ρ) (B r₂) ∧ InjOn Φ (ball p ρ) ∧
      ∀ y ∈ ball p ρ, ContDiffAt ℝ 1 Φ y ∧ X₂ (Φ y) = X₁ y ∧
        D Φ y = Q₂.comp (D X₁ y) ∧ (D X₂ (Φ y)).comp (D Φ y) = D X₁ y ∧
        c ≤ |(D Φ y).det| ∧ ‖D Φ y‖ ≤ M ∧ N₂ (Φ y) = ε • N₁ y := by
  intro Φ
  have hpq : Φ p = q := by unfold Φ; rw [he, (h₂ q hq).2.2.2.2.2]
  have hΦ (y) (hy : y ∈ B r₁) : ContDiffAt ℝ 1 Φ y := by
    have hc : ContDiffAt ℝ 1 X₁ y := (h₁ y hy).1.of_le (by decide)
    exact Q₂.contDiff.contDiffAt.comp y (hc.sub contDiffAt_const)
  have hc := (hΦ p hp).continuousAt
  have hh : ∀ᶠ y in 𝓝 p, Φ y ∈ B r₂ ∧ X₂ (Φ y) = X₁ y := by
    rw [← he] at ho
    have H := (h₁ p hp).1.continuousAt.eventually (mem_nhdsWithin_iff_eventually.mp ho)
    filter_upwards [isOpen_ball.eventually_mem hp, H] with y hy hy'
    obtain ⟨z,hz,hzy⟩ := hy' (h₁ y hy).2.2.2.2.1
    have h : Φ y = z := by unfold Φ; rw [← hzy, (h₂ z hz).2.2.2.2.2]
    exact h.symm ▸ (show z ∈ B r₂ ∧ X₂ z = X₁ y from ⟨hz,hzy⟩)
  have hd : ∀ᶠ y in 𝓝 p, (D X₂ (Φ y)).comp (D Φ y) = D X₁ y := by
    filter_upwards [isOpen_ball.eventually_mem hp, hh, hh.eventually_nhds] with y hy hy' h
    have hX := ((h₂ _ hy'.1).1.differentiableAt (by decide)).hasFDerivAt.comp y
      ((hΦ y hy).differentiableAt one_ne_zero).hasFDerivAt
    exact hX.unique (((h₁ y hy).1.differentiableAt (by decide)).hasFDerivAt.congr_of_eventuallyEq
      (h.mono fun _ hz => hz.2))
  have hQ := higher_projection_deriv (fun y hy => (h₁ y hy).1)
    (fun y hy => (h₁ y hy).2.2.2.2.2)
  let σ := fun y => ⟪N₁ y, N₂ (Φ y)⟫
  have hs : ∀ᶠ y in 𝓝 p, (σ y = 1 ∨ σ y = -1) ∧ N₂ (Φ y) = σ y • N₁ y := by
    filter_upwards [isOpen_ball.eventually_mem hp, hh, hd] with y hy hy' h
    obtain ⟨_,_,hn,ht,_⟩ := h₁ y hy
    obtain ⟨_,_,hm,hu,_⟩ := h₂ _ hy'.1
    refine overlap_unit_normal (Function.LeftInverse.injective (hQ y hy)) hn hm ht ?_
    intro v
    rw [← h, ContinuousLinearMap.comp_apply, hu]
  have hσ := hs.self_of_nhds.1
  have hσc : ContinuousAt σ p := (h₁ p hp).2.1.continuousAt.inner
    ((h₂ (Φ p) (hpq.symm ▸ hq)).2.1.continuousAt.comp hc)
  have heσ : ∀ᶠ y in 𝓝 p, N₂ (Φ y) = σ p • N₁ y := by
    have hne : σ p ≠ -σ p := by rcases hσ with h | h <;> norm_num [h]
    filter_upwards [hs, hσc.eventually_ne hne] with y hy hy'
    have h : σ y = σ p := by
      rcases hσ with h | h
      · rw [h] at hy' ⊢
        exact hy.1.resolve_right hy'
      · rw [h, neg_neg] at hy'
        exact (hy.1.resolve_left hy').trans h.symm
    rw [hy.2, h]
  have hdet := overlap_det (hQ p hp) hd.self_of_nhds
  have hdc := (hΦ p hp).continuousAt_fderiv one_ne_zero
  have hdown : ∀ᶠ y in 𝓝 p, |(D Φ p).det| / 2 < |(D Φ y).det| :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hdc).abs.eventually
      (lt_mem_nhds (half_lt_self hdet))
  have hup := hdc.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨ρ,hρ,h⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.eventually_mem hp).and (hh.and (hd.and (hdown.and (hup.and heσ)))))
  refine ⟨hpq,ρ,|(D Φ p).det| / 2,‖D Φ p‖ + 1,σ p,hρ,half_pos hdet,
    add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos,hσ,fun _ hy => (h hy).1,
    fun _ hy => (h hy).2.1.1,?_,?_⟩
  · intro y hy z hz hyz
    have hh' : X₁ y = X₁ z := by rw [← (h hy).2.1.2, hyz, (h hz).2.1.2]
    rw [← (h₁ _ (h hy).1).2.2.2.2.2, hh', (h₁ _ (h hz).1).2.2.2.2.2]
  intro y hy
  obtain ⟨hy',⟨_,hxy⟩,hd',hdn,hup',he'⟩ := h hy
  refine ⟨hΦ _ hy',hxy,?_,hd',hdn.le,hup'.le,he'⟩
  exact (Q₂.hasFDerivAt.comp y
    (((h₁ y hy').1.differentiableAt (by decide)).hasFDerivAt.sub_const x₂)).fderiv

end RemovableSingularityLean.OneSidedCurvature
