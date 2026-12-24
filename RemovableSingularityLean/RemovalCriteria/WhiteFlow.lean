/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteRegular
public import RemovableSingularityLean.FiniteGenus.ProjectedField
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Local transport in the squared-radius coordinate

§3. Extend the normalized tangential gradient to one ambient
patch. The extension preserves the defining function throughout the
patch, so the solutions starting on the given surface stay there.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {x : E3} {R : ℝ}

/-- Velocity for which half the radius squared increases at unit speed. -/
@[expose] noncomputable def whiteVelocity (hs : embedded_surface S) (x : E3) : E3 :=
  (‖surfaceProjection hs x x‖ ^ 2)⁻¹ • surfaceProjection hs x x

private theorem dq (y : E3) : HasFDerivAt q (innerSL ℝ y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (2 : ℝ)⁻¹
  rw [two_smul, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul] at h
  simpa only [div_eq_inv_mul] using h

/-- A common C¹ extension on a neighborhood, with both derivative
identities holding even at points off the surface. -/
theorem white_velocity_patch (hs : embedded_surface S)
    (hx : x ∈ S ∩ closedBall (0 : E3) R) (hz : surface_critical S 0 R q = ∅) :
    ∃ (f : E3 → ℝ) (Z : E3 → E3), ContDiffAt ℝ 1 Z x ∧
      ∀ᶠ y in 𝓝 x, (y ∈ S ↔ f y = 0) ∧ DifferentiableAt ℝ f y ∧
        fderiv ℝ f y (Z y) = 0 ∧ ⟪y, Z y⟫ = 1 ∧ (y ∈ S → Z y = whiteVelocity hs y) := by
  obtain ⟨f, hf⟩ := hs x hx.1
  let N := gapLocalNormal f
  let v := fun y : E3 => y - ⟪y, N y⟫ • N y
  let Z := fun y : E3 => (‖v y‖ ^ 2)⁻¹ • v y
  have hN := gap_local_normal_eventually hf
  have hn : ContDiffAt ℝ 1 N x := hN.self_of_nhds.1
  have hv : ContDiffAt ℝ 1 v x := contDiffAt_id.sub ((contDiffAt_id.inner ℝ hn).smul hn)
  have he : v x ≠ 0 := by
    intro he
    have hc : x ∈ surface_critical S 0 R q := by
      refine ⟨hx, f, hf, fun w hw => ?_⟩
      rw [(dq x).fderiv, innerSL_apply_apply]
      conv_lhs => lhs; rw [show x = ⟪x, N x⟫ • N x from sub_eq_zero.mp he]
      rw [real_inner_smul_left, show ⟪N x, w⟫ = 0 from (hN.self_of_nhds.2.2.2 w).mp hw,
        mul_zero]
    simp [hz] at hc
  have hc : ContDiffAt ℝ 1 Z x :=
    ((hv.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))).smul hv
  refine ⟨f, Z, hc, ?_⟩
  filter_upwards [hN, hf.2.2, hv.continuousAt.eventually_ne he] with y hy hy' hvy
  have hu : ‖N y‖ = 1 := hy.2.1
  have ht : ⟪N y, v y⟫ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one]
    rw [real_inner_comm, sub_self]
  refine ⟨hy', hy.2.2.1.1.contDiffAt.differentiableAt (by norm_num), ?_, ?_, ?_⟩
  · rw [show Z y = (‖v y‖ ^ 2)⁻¹ • v y from rfl, map_smul, (hy.2.2.2 _).mpr ht, smul_zero]
  · have hi : ⟪v y, v y⟫ = ⟪y, v y⟫ := by
      conv_lhs => lhs; change y - ⟪y, N y⟫ • N y
      rw [inner_sub_left, real_inner_smul_left, ht, mul_zero, sub_zero]
    change ⟪y, (‖v y‖ ^ 2)⁻¹ • v y⟫ = 1
    rw [real_inner_smul_right, ← hi, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hvy))]
  · intro hys
    obtain ⟨φ, hφ⟩ := normal_chart_of_equation hys hy.2.2.1 hu hy.2.2.2
    rw [whiteVelocity, hφ.project hs]

private theorem flow_constant {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u 0 t) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : u s = u t :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hu z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hu z hz).deriv) hs ht

/-- The actual local radial transport is jointly continuous for nearby
initial data. Its time parameter translates half the squared radius. -/
theorem white_local_flow (hs : embedded_surface S)
    (hx : x ∈ S ∩ closedBall (0 : E3) R) (hz : surface_critical S 0 R q = ∅) :
    ∃ (U : Set E3) (a : ℝ) (Φ : E3 × ℝ → E3), IsOpen U ∧ x ∈ U ∧ 0 < a ∧
      ContinuousOn Φ (U ×ˢ Ioo (-a) a) ∧
      ∀ y ∈ S ∩ U, Φ (y, 0) = y ∧ ∀ t ∈ Ioo (-a) a,
        Φ (y, t) ∈ S ∧ q (Φ (y, t)) = q y + t ∧
        HasDerivAt (fun s => Φ (y, s)) (whiteVelocity hs (Φ (y, t))) t := by
  obtain ⟨f, Z, hc, he⟩ := white_velocity_patch hs hx hz
  obtain ⟨ε, hε, _, r, _, _, hr, hpic⟩ := IsPicardLindelof.of_contDiffAt_one hc
  obtain ⟨Φ, hΦ, hct⟩ := (hpic 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub, zero_add] at hΦ hct
  have hr' : 0 < (r : ℝ) := hr
  let B := closedBall x (r : ℝ) ×ˢ Icc (-ε) ε
  have hb : B ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds x hr') (Icc_mem_nhds (neg_lt_zero.mpr hε) hε)
  have h0 := (hΦ x (mem_closedBall_self hr'.le)).1
  have hlim : Tendsto Φ (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa only [h0] using (hct.continuousAt hb).tendsto
  obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp
    (inter_mem hb (hlim.eventually he))
  obtain ⟨a, ha, hav⟩ := Metric.mem_nhds_iff.mp hv
  have hdom (y) (hy : y ∈ interior U) (t) (ht : t ∈ Ioo (-a) a) :=
    hsub (show (y, t) ∈ U ×ˢ V from ⟨interior_subset hy,
      hav (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht))⟩)
  refine ⟨interior U, a, Φ, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, ha,
    hct.mono (fun z hz' => (hdom _ hz'.1 _ hz'.2).1), ?_⟩
  intro y hy
  have ht0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hy0 := (hΦ y (hdom y hy.2 0 ht0).1.1).1
  let γ := fun t => Φ (y, t)
  have hd (t) (ht : t ∈ Ioo (-a) a) : HasDerivAt γ (Z (γ t)) t := by
    have h := hdom y hy.2 t ht
    exact ((hΦ y h.1.1).2 t h.1.2).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs' => (hdom y hy.2 s hs').1.2)
  have hf (t) (ht : t ∈ Ioo (-a) a) : HasDerivAt (f ∘ γ) 0 t := by
    have h := (hdom y hy.2 t ht).2
    exact h.2.2.1 ▸ h.2.1.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hq (t) (ht : t ∈ Ioo (-a) a) : HasDerivAt (fun s => q (γ s) - s) 0 t := by
    have h := ((dq _).comp_hasDerivAt t (hd t ht)).sub (hasDerivAt_id' t)
    rw [innerSL_apply_apply, (hdom y hy.2 t ht).2.2.2.2.1, sub_self] at h
    exact h
  refine ⟨hy0, ?_⟩
  intro t ht
  have h := (hdom y hy.2 t ht).2
  have hs' : Φ (y, t) ∈ S := by
    apply h.1.mpr
    rw [show f (Φ (y, t)) = f (Φ (y, 0)) from flow_constant hf ht ht0]
    exact (hdom y hy.2 0 ht0).2.1.mp (hy0.symm ▸ hy.1)
  have hq' := flow_constant hq ht ht0
  rw [sub_zero, show γ 0 = y from hy0] at hq'
  exact ⟨hs', sub_eq_iff_eq_add.mp hq', h.2.2.2.2 hs' ▸ hd t ht⟩

end RemovableSingularityLean.RemovalCriteria
