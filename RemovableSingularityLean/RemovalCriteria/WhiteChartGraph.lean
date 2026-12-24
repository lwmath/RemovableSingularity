/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksFill
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Positivity

/-!
# An exact graph in the original coordinates

§1 and §3. Undo both dilations and shrink the open set in the
original chart by a cylindrical cut. The graph over the full smaller
planar ball is then the image of the entire extension in this open set.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1

variable {N : Type*} [TopologicalSpace N] {S Ω : Set N} {p : N}
  {e : OpenPartialHomeomorph N E3} {t h : ℝ}

private theorem chart_germ (hep : p ∈ e.source) (ht : 0 < t)
    (hΩ : p ∈ Ω) (hp : proper_in S (Ω \ {p})) (ha : p ∈ closure S) :
    let M := ((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩ B
    ∀ᶠ z : E3 in 𝓝 0, z ∈ insert 0 M ↔
      e p + t • z ∈ e '' ((closure S ∩ Ω) ∩ e.source) := by
  intro M
  rw [closure_inter_eq_insert hp hΩ ha]
  filter_upwards [ball_mem_nhds (0 : E3) one_pos] with z hz
  constructor
  · rintro (rfl | ⟨⟨x, ⟨hx, hx'⟩, heq⟩, _⟩)
    · exact ⟨p, ⟨mem_insert _ _, hep⟩, by simp⟩
    · exact ⟨x, ⟨mem_insert_of_mem _ hx, hx'⟩, heq⟩
  · rintro ⟨x, ⟨(rfl | hx), hx'⟩, heq⟩
    · have hzero : t • z = 0 := (left_eq_add.mp heq)
      exact Or.inl ((smul_eq_zero.mp hzero).resolve_left ht.ne')
    · exact Or.inr ⟨⟨x, ⟨hx,hx'⟩, heq⟩, hz⟩

theorem white_chart_graph {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {f : Plane → ℝ} {s : ℝ} (hep : p ∈ e.source) (ht : 0 < t) (hh : 0 < h)
    (ho : IsOpen Ω) (hΩ : p ∈ Ω) (hp : proper_in S (Ω \ {p})) (ha : p ∈ closure S)
    (hn : ‖n‖ = 1) (hi : ∀ y, ⟪n, i y⟫ = 0) (hs : 0 < s) (hs' : s ≤ 1) (hf : f 0 = 0)
    (hc : ∀ y ∈ ball (0 : Plane) 1, ContDiffAt ℝ 2 f y)
    (hg : let M := ((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩ B
      insert 0 M =ᶠ[𝓝 (0 : E3)]
        (fun y : Plane => h • (i y + f y • n)) '' ball (0 : Plane) 1) :
    let a := t * h
    let u := fun y : Plane => a * f (a⁻¹ • y)
    ∃ (O : Set N) (r : ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ Ω ∩ e.source ∧ 0 < r ∧ r ≤ a * s ∧
      u 0 = 0 ∧ e '' ((closure S ∩ Ω) ∩ O) =
        (fun y : Plane => e p + i y + u y • n) '' ball (0 : Plane) r ∧
      ∀ y ∈ ball (0 : Plane) r, ContDiffAt ℝ 2 u y := by
  intro a u
  have ha₀ : 0 < a := mul_pos ht hh
  let β := fun w : E3 => t⁻¹ • (w - e p)
  let P := fun y => e p + i y + u y • n
  let Q := fun y => h • (i y + f y • n)
  have he (y : Plane) : P (a • y) = e p + t • Q y := by
    simp only [P, Q, u, map_smul, inv_smul_smul₀ ha₀.ne', smul_add, smul_smul, add_assoc,
      mul_assoc, a]
  have hb (z : E3) : β (e p + t • z) = z := by simp [β, ht.ne']
  have hu : ∀ᶠ z : E3 in 𝓝 0,
      z ∈ Q '' ball (0 : Plane) 1 ↔ e p + t • z ∈ e '' ((closure S ∩ Ω) ∩ e.source) := by
    filter_upwards [chart_germ hep ht hΩ hp ha, hg] with z hz heq
    exact heq.symm.trans hz
  obtain ⟨W, hW, hw, h0⟩ := _root_.mem_nhds_iff.mp hu
  change ∀ ⦃z⦄, z ∈ W → (z ∈ Q '' ball (0 : Plane) 1 ↔
    e p + t • z ∈ e '' ((closure S ∩ Ω) ∩ e.source)) at hW
  have hQ : ContinuousAt Q 0 :=
    (i.continuous.continuousAt.add
      ((hc 0 (mem_ball_self one_pos)).continuousAt.smul continuousAt_const)).const_smul h
  have hz : Q 0 = 0 := by simp [Q, hf]
  obtain ⟨b, hb₀, hsub⟩ := Metric.mem_nhds_iff.mp
    (hQ.preimage_mem_nhds (hw.mem_nhds (hz.symm ▸ h0 : Q 0 ∈ W)))
  let d := min b s
  let r := a * d
  have hd : 0 < d := lt_min hb₀ hs
  have hr : 0 < r := mul_pos ha₀ hd
  let V := {w : E3 | β w ∈ W ∧ ‖diskBase n (w - e p)‖ < r}
  let O := (Ω ∩ e.source) ∩ e ⁻¹' V
  have hV : IsOpen V := (hw.preimage (show Continuous β by unfold β; fun_prop)).inter
    (isOpen_lt ((diskBase_continuous n).comp (continuous_id.sub continuous_const)).norm
      continuous_const)
  have hy (y : Plane) : a • y ∈ ball (0 : Plane) r ↔ y ∈ ball (0 : Plane) d := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha₀.le]
    exact mul_lt_mul_iff_right₀ ha₀
  have hproj (y : Plane) : ‖diskBase n (P y - e p)‖ = ‖y‖ := by
    rw [show P y - e p = i y + u y • n by simp [P, add_assoc], diskBase_graph hn (hi y),
      i.norm_map]
  refine ⟨O, r, ?_, ⟨⟨hΩ, hep⟩, ?_⟩, inter_subset_left, hr,
    mul_le_mul_of_nonneg_left (min_le_right _ _) ha₀.le, by simp [u,hf], ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem
      ((ho.inter e.open_source).mem_nhds hx.1) ?_
    exact (e.continuousAt hx.1.2).preimage_mem_nhds (hV.mem_nhds hx.2)
  · change β (e p) ∈ W ∧ ‖diskBase n (e p - e p)‖ < r
    simp [β, diskBase, h0, hr]
  · ext w
    constructor
    · rintro ⟨x, ⟨hx, ⟨_, hx'⟩, hwx⟩, rfl⟩
      have he' : e p + t • β (e x) = e x := by simp [β, ht.ne']
      obtain ⟨y, _, hxy⟩ := (hW hwx.1).mpr ⟨x, ⟨hx, hx'⟩, he'.symm⟩
      have heq : P (a • y) = e x := (he y).trans (by rw [hxy, he'])
      refine ⟨a • y, mem_ball_zero_iff.mpr ?_, heq⟩
      rw [← hproj, heq]
      exact hwx.2
    · rintro ⟨y, hyr, rfl⟩
      let z := a⁻¹ • y
      have heq : a • z = y := smul_inv_smul₀ ha₀.ne' _
      have hzd := (hy z).mp (heq.symm ▸ hyr)
      have hzW : Q z ∈ W := hsub (ball_subset_ball (min_le_left b s) hzd)
      have hyz : P y = e p + t • Q z := by rw [← he z, heq]
      obtain ⟨x, ⟨hx, hx'⟩, hex⟩ := (hW hzW).mp
        ⟨z, ball_subset_ball ((min_le_right b s).trans hs') hzd, rfl⟩
      refine ⟨x, ⟨hx, ⟨hx.2, hx'⟩, ?_⟩, hex.trans hyz.symm⟩
      change β (e x) ∈ W ∧ ‖diskBase n (e x - e p)‖ < r
      rw [hex, hb, ← hyz, hproj]
      exact ⟨hzW, mem_ball_zero_iff.mp hyr⟩
  · intro y hyr
    have hy' : a⁻¹ • y ∈ ball (0 : Plane) d := (hy _).mp (by rwa [smul_inv_smul₀ ha₀.ne'])
    exact (contDiffAt_const (c := a)).mul ((hc _ (ball_subset_ball ((min_le_right b s).trans hs') hy')).comp
      (f := fun z : Plane => a⁻¹ • z) y (by fun_prop))

end RemovableSingularityLean.RemovalCriteria
