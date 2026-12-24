/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteChartInsert
public import RemovableSingularityLean.RemovalCriteria.WhiteChartGraph
public import RemovableSingularityLean.RemovalCriteria.WhiteDiskGraph
import Mathlib.Tactic.NormNum

/-!
# The filled comparison graph on the manifold

§1 and §3. Pull the embedded surface back through the chart.
The height in the original coordinates uses the product of the
counting scale and the comparison scale.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff Manifold

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "I₃" => 𝓘(ℝ, E3)

theorem white_return {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    {S Ω : Set N} {p : N} {e : OpenPartialHomeomorph N E3} {t h d : ℝ}
    {n : E3} {v : ℝ → E3 → ℝ} {F : E3 → E3 → ℝ}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hep : p ∈ e.source)
    (ht : 0 < t) (hh : 0 < h) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hs : embedded_surface S) (hp : proper_in S (Ω \ {p})) (ha : p ∈ closure S)
    (hn : ‖n‖ = 1) (hv : comparisonDisks F n v d) (hz : v 0 0 = 0)
    (hg : let M := ((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩ B
      M =ᶠ[𝓝 (0 : E3)] (fun x : E3 => h • x) '' puncturedDisk n (v 0))
    (hM : embedded_surface (insert 0 (((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩
      B))) :
    embedded_surface (closure S ∩ Ω) ∧
      ∃ (O : Set N) (r : ℝ) (i : Plane →ₗᵢ[ℝ] E3),
        let a := t * h
        let u := fun y : Plane => a * (v 0 ∘ i) (a⁻¹ • y)
        IsOpen O ∧ p ∈ O ∧ O ⊆ Ω ∩ e.source ∧ 0 < r ∧ r ≤ a * (1 / 32) ∧
        (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
        e '' ((closure S ∩ Ω) ∩ O) = (fun y => e p + i y + u y • n) '' ball (0 : Plane) r ∧
        ∀ y ∈ ball (0 : Plane) r, ContDiffAt ℝ 2 u y := by
  obtain ⟨i, hi, hc, hgraph⟩ := white_disk_graph hn hz
    (fun y hy hy' => (hv.2.2.2 0 (by constructor <;> norm_num) y hy hy').1)
  have heq : (fun y : Plane => h • (i y + (v 0 ∘ i) y • n)) '' ball (0 : Plane) 1 =
      insert 0 ((fun z : E3 => h • z) '' puncturedDisk n (v 0)) := by
    have H := congrArg (Set.image (fun z : E3 => h • z)) hgraph.symm
    rw [image_insert_eq, smul_zero, image_image] at H
    exact H
  obtain ⟨O, r, hO, hOp, hsub, hr, hr', hu, hu', hcu⟩ :=
    white_chart_graph hep ht hh ho hΩ hp ha hn hi (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num) (by simp [hz]) hc (by
        rw [heq]
        filter_upwards [hg] with x hx
        exact or_congr Iff.rfl hx)
  exact ⟨white_chart_insert he hep ht hΩ hs hp ha hM, O, r, i, hO, hOp, hsub, hr, hr',
    hi, hu, hu', hcu⟩

end RemovableSingularityLean.RemovalCriteria
