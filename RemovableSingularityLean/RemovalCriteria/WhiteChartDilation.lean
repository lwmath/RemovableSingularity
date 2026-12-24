/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartDilationFlow
import RemovableSingularityLean.Foundations.Localization

/-!
# Undo the counting dilation on a stationary filled surface

§2 and §3. A field in the open ball tests only the part
of the surface there. Restore the rest of the chart image before
applying the dilation formula at the reciprocal scale.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry

local notation "B" => ball (0 : E3) 1

theorem white_chart_dilation {F : E3 → E3 → ℝ} {S : Set E3} {p : E3} {t : ℝ} (ht : 0 < t)
    (h : stationary (N := E3) (fun y => F (p + t • y))
      (insert 0 (((fun y : E3 => p + t • y) ⁻¹' S) ∩ B)) B) :
    stationary (N := E3) F (insert p S) (ball p t) := by
  let a := fun y : E3 => p + t • y
  let b := fun y : E3 => -(t⁻¹ • p) + t⁻¹ • y
  have ha (y : E3) : a (b y) = y := by
    simp [a, b, smul_add, smul_inv_smul₀ ht.ne']
  have hb (y : E3) : b (a y) = y := by
    simp [a, b, smul_add, inv_smul_smul₀ ht.ne']
  have him (U : Set E3) : b '' U = a ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact show a (b y) ∈ U from (ha y).symm ▸ hy
    · exact fun hx => ⟨a x, hx, hb x⟩
  have hB : b '' ball p t = B := by
    rw [him]
    ext x
    rw [mem_preimage, mem_ball, dist_eq_norm, mem_ball_zero_iff]
    simp only [a, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_iff_lt_one_right ht)
  let M := insert 0 ((a ⁻¹' S) ∩ B)
  have heq : b '' insert p S ∩ B = M ∩ B := by
    rw [image_insert_eq, him, show b p = 0 from neg_add_cancel _]
    ext x
    simp only [M, mem_inter_iff, mem_insert_iff]
    tauto
  have hs : stationary (N := E3) (fun y => F (a y)) (b '' insert p S) (b '' ball p t) := by
    rw [hB]
    intro X hx W ho hc hw hX
    obtain ⟨ε, Φ, E, hε, hΦ, hf, he, ht'⟩ := h X hx W ho hc hw hX
    refine ⟨ε, Φ, E, hε, hΦ, hf, ?_, ht'⟩
    intro s htime
    apply (he s htime).congr_surface
    have hsub := hX.trans ((subset_closure (s := W)).trans hw)
    have hloc : Φ s '' (b '' insert p S) ∩ B = Φ s '' M ∩ B := by
      rw [variation_flow_inter hx hΦ hf hsub htime, variation_flow_inter hx hΦ hf hsub htime,
        heq]
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds (hw (subset_closure hy))] with z hz
    exact ⟨fun h => (show z ∈ Φ s '' (b '' insert p S) ∩ B from hloc.symm ▸ ⟨h, hz⟩).1,
      fun h => (show z ∈ Φ s '' M ∩ B from hloc ▸ ⟨h, hz⟩).1⟩
  have hf := stationary_chart_dilation (G := fun y => F (a y)) (x₀ := -(t⁻¹ • p))
    (S := insert p S) (V := ball p t) (inv_pos.mpr ht) hs
  change stationary (N := E3) (fun y => F (a (b y))) (insert p S) (ball p t) at hf
  simpa only [ha] using hf

end RemovableSingularityLean.RemovalCriteria
