/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteMinimum
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local radial sublevels in White's argument

§3. The Hessian bound at the center of a graph persists with a
smaller constant in a coordinate disk. Convexity on the disk yields
preconnected sublevels in arbitrarily small ambient neighborhoods. One
neighborhood works for all levels.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S : Set E3} {x n : E3} {φ : Plane → E3}

private theorem white_hessian_near {g : Plane → ℝ} (hc : ContDiffAt ℝ 2 g 0)
    (hh : ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) 0 v v) :
    ∀ᶠ a in 𝓝 0, ContDiffAt ℝ 2 g a ∧
      ∀ v, 1 / 4 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) a v v := by
  let H := fderiv ℝ (fderiv ℝ g)
  have ht : ContinuousAt H 0 :=
    (hc.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have he := ht.eventually (ball_mem_nhds (H 0) (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hc.eventually (by norm_num), he] with a ha h
  refine ⟨ha, fun v => ?_⟩
  have h' := (dist_eq_norm (H a) (H 0)).symm.trans_lt h
  have hb := ((H a - H 0) v).le_of_opNorm_le ((H a - H 0).le_of_opNorm_le h'.le v) v
  rw [sub_apply, sub_apply, Real.norm_eq_abs, mul_assoc, ← sq] at hb
  unfold H at hb
  linarith only [(abs_le.mp hb).1, hh v]

private theorem white_convex_disk {D : Set Plane} {g : Plane → ℝ} (hD : Convex ℝ D)
    (hg : ∀ a ∈ D, ContDiffAt ℝ 2 g a ∧
      ∀ v, 1 / 4 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ g) a v v) :
    ConvexOn ℝ D g := by
  refine ⟨hD, ?_⟩
  intro u hu v hv a b ha hb hab
  let γ : ℝ → Plane := AffineMap.lineMap u v
  have hγ (t : ℝ) : HasDerivAt γ (v - u) t := AffineMap.hasDerivAt_lineMap
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hg (γ t) (hD.lineMap_mem hu hv ht)
  have hconv : ConvexOn ℝ (Icc 0 1) (g ∘ γ) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun t => fderiv ℝ g (γ t) (v - u))
      (f'' := fun t => fderiv ℝ (fderiv ℝ g) (γ t) (v - u) (v - u)) ?_ ?_ ?_ ?_
    · exact fun t ht =>
        ((hm t ht).1.continuousAt.comp (hγ t).continuousAt).continuousWithinAt
    · intro t ht
      have hd := (hm t (interior_subset ht)).1.differentiableAt (by norm_num)
      exact (hd.hasFDerivAt.comp_hasDerivAt t (hγ t)).hasDerivWithinAt
    · intro t ht
      have hc := (hm t (interior_subset ht)).1.fderiv_right (m := 1) (by norm_num)
      have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ t)
      have he := hd.clm_apply (hasDerivAt_const t (v - u))
      rw [map_zero, add_zero] at he
      exact he.hasDerivWithinAt
    · exact fun t ht => le_trans (mul_nonneg (by norm_num) (sq_nonneg _))
        ((hm t (interior_subset ht)).2 _)
  have h := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have h₁ : 1 - b = a := sub_eq_iff_eq_add.mpr hab.symm
  simp only [Function.comp_apply, γ, mul_zero, zero_add, smul_eq_mul, mul_one,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_module u v b, h₁] at h
  exact h

private theorem white_sublevel_closure {D : Set Plane} {g : Plane → ℝ} (hg : ConvexOn ℝ D g)
    {c : ℝ} {u v : Plane} (hu : u ∈ D) (hu' : g u < c) (hv : v ∈ D) (hv' : g v ≤ c) :
    v ∈ closure {z ∈ D | g z < c} := by
  refine closure_mono ?_ (segment_subset_closure_openSegment (right_mem_segment ℝ u v))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hg.1 hu hv ha.le hb.le hab, (hg.2 hu hv ha.le hb.le hab).trans_lt ?_⟩
  calc
    _ < a • c + b • c := add_lt_add_of_lt_of_le (smul_lt_smul_of_pos_left hu' ha)
      (smul_le_smul_of_nonneg_left hv' hb.le)
    _ = c := by rw [← add_smul, hab, one_smul]

/-- Every neighborhood contains an open neighborhood on which
the strict and weak radial sublevels are preconnected for all heights.
Whenever the strict sublevel is nonempty it is dense in the weak one. -/
theorem white_radial_sublevels (h : normal_chart S x n φ)
    (hh : ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v)
    {V : Set E3} (hV : V ∈ 𝓝 x) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∀ c : ℝ,
      IsPreconnected (S ∩ U ∩ {y | f₀ y < c}) ∧
      IsPreconnected (S ∩ U ∩ {y | f₀ y ≤ c}) ∧
      ((S ∩ U ∩ {y | f₀ y < c}).Nonempty →
        S ∩ U ∩ {y | f₀ y ≤ c} ⊆ closure (S ∩ U ∩ {y | f₀ y < c})) := by
  obtain ⟨_, h0, hc, hm, ⟨Q, hleft, hright⟩, _⟩ := h
  obtain ⟨W, hW, ho, hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hV hright)
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := h0 ▸ hc.continuousAt
  have hf : ContDiff ℝ 2 f₀ := (contDiff_norm_sq ℝ).div_const 2
  have hg := white_hessian_near (hf.contDiffAt.comp 0 hc) hh
  have hl := (hm.and hleft).and ((ht.eventually (ho.mem_nhds hx)).and
    ((hc.eventually (by norm_num)).and hg))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hl
  let D := ball (0 : Plane) r
  let U := W ∩ (fun y => Q (y - x)) ⁻¹' D
  have hq : Continuous (fun y => Q (y - x)) :=
    Q.continuous.comp (continuous_id.sub continuous_const)
  have he : S ∩ U = φ '' D := by
    ext y
    constructor
    · exact fun hy => ⟨Q (y - x), hy.2.2, (hW hy.2.1).2 hy.1⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨⟨hs, hp⟩, hw, _⟩ := hball a ha
      exact ⟨hs, hw, show Q (φ a - x) ∈ D by rwa [hp]⟩
  have hconv : ConvexOn ℝ D (f₀ ∘ φ) :=
    white_convex_disk (convex_ball _ _) fun a ha => (hball a ha).2.2.2
  have hcont (a) (ha : a ∈ D) := (hball a ha).2.2.1.continuousAt
  refine ⟨U, ho.inter (isOpen_ball.preimage hq), ⟨hx, ?_⟩, fun _ hy => (hW hy.1).1, fun c => ?_⟩
  · change Q (x - x) ∈ D
    rw [sub_self, map_zero]
    exact mem_ball_self hr
  rw [he, ← image_inter_preimage, ← image_inter_preimage]
  refine ⟨(hconv.convex_lt c).isPreconnected.image φ (fun a ha =>
    (hcont a ha.1).continuousWithinAt), (hconv.convex_le c).isPreconnected.image φ
      (fun a ha => (hcont a ha.1).continuousWithinAt), ?_⟩
  rintro ⟨_, u, ⟨hu, hlu⟩, rfl⟩ _ ⟨v, ⟨hv, hlv⟩, rfl⟩
  exact mem_closure_image (hcont v hv) (white_sublevel_closure hconv hu hlu hv hlv)

/-- A noncritical point is approached by surface points at smaller
radius. No global selection of a normal or a descent field is needed. -/
theorem white_radial_closure {R : ℝ} (hs : embedded_surface S)
    (hx : x ∈ S ∩ closedBall (0 : E3) R) (hne : x ∉ surface_critical S 0 R f₀) :
    x ∈ closure (S ∩ {y | f₀ y < f₀ x}) := by
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx.1
  have hf : ContDiff ℝ 2 f₀ := (contDiff_norm_sq ℝ).div_const 2
  have he := h.critical_iff hs hx (hf.differentiable (by norm_num) x)
  rw [mem_closure_iff_frequently]
  by_contra hn
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := h.2.1 ▸ h.2.2.1.continuousAt
  have hm : IsLocalMin (f₀ ∘ φ) 0 := by
    filter_upwards [h.2.2.2.1, ht.eventually (not_frequently.mp hn)] with a ha ha'
    change f₀ (φ 0) ≤ f₀ (φ a)
    rw [h.2.1]
    exact not_lt.mp fun hlt => ha' ⟨ha, hlt⟩
  exact hne (he.mpr hm.fderiv_eq_zero)

end RemovableSingularityLean.RemovalCriteria
