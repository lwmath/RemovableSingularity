/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartComparison
public import RemovableSingularityLean.LocalGeometry.ChartMetric
import RemovableSingularityLean.LocalGeometry.ChartPlane
import RemovableSingularityLean.LocalGeometry.ChartFlat
import Mathlib.Tactic.Ring

/-!
# Local comparison of surface areas across the chart

§2. Compare with the fixed metric at the center, then project
to the tangent plane in each of the two norms. The three secant comparisons
cost at most K⁶ in area, for every K greater than one.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Manifold MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

private theorem chart_three_factors {a b c d f r J : ℝ≥0∞}
    (hab : a ≤ r ^ 2 * b) (hba : b ≤ r ^ 2 * a)
    (hbc : b ≤ r ^ 2 * c) (hcb : c ≤ r ^ 2 * b)
    (hcd : c = J * d) (hdf : d ≤ r ^ 2 * f) (hfd : f ≤ r ^ 2 * d) :
    a ≤ r ^ 6 * (J * f) ∧ J * f ≤ r ^ 6 * a := by
  constructor
  · calc
      a ≤ r ^ 2 * (r ^ 2 * c) := hab.trans (mul_le_mul_right hbc _)
      _ ≤ r ^ 2 * (r ^ 2 * (J * (r ^ 2 * f))) := by rw [hcd]; gcongr
      _ = _ := by ring
  · calc
      J * f ≤ J * (r ^ 2 * d) := mul_le_mul_right hfd _
      _ = r ^ 2 * c := by rw [hcd, mul_left_comm]
      _ ≤ r ^ 2 * (r ^ 2 * (r ^ 2 * a)) :=
        mul_le_mul_right (hcb.trans (mul_le_mul_right hba _)) _
      _ = _ := by ring

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]

/-- The area estimate on every subset of one neighborhood of a regular
point. The chart Jacobian is frozen at the center. -/
theorem chart_area_local {A : Set E3} {y n : E3} {f : E3 → ℝ}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) (hn : ‖n‖ = 1) (hf : defines_surface_at 1 f A y)
    (hD : ∀ v, fderiv ℝ f y v = 0 → ⟪n, v⟫ = 0) {K : ℝ} (hK : 1 < K) :
    let J := ENNReal.ofReal (chartWeight e y * ‖chartNormal e y n‖)
    ∃ U : Set E3, IsOpen U ∧ y ∈ U ∧ ∀ s : Set E3, s ⊆ A ∩ U →
      surfaceMeasure N (e.symm '' s) ≤ ENNReal.ofReal K ^ 6 * (J * surfaceMeasure E3 s) ∧
      J * surfaceMeasure E3 s ≤ ENNReal.ofReal K ^ 6 * surfaceMeasure N (e.symm '' s) := by
  intro J
  let L := chartLift e y
  let P := chartProject n hn
  let p := fun z => (P z : E3)
  let : MeasurableSpace (TangentSpace I₃ (e.symm y)) := borel _
  let : BorelSpace (TangentSpace I₃ (e.symm y)) := ⟨rfl⟩
  have hk := zero_le_one.trans hK.le
  obtain ⟨U, hu, hyu, _, h₁⟩ := chart_metric_comparison he hs hy hK
  obtain ⟨V, hv, hyv, h₂⟩ :=
    chart_flat_comparison (L := L) hf hn hD (chartLift_bijective he hs hy).1 hK
  obtain ⟨W, hw, hyw, h₃⟩ :=
    chart_flat_comparison (L := ContinuousLinearMap.id ℝ E3) hf hn hD Function.injective_id hK
  refine ⟨U ∩ (V ∩ W), hu.inter (hv.inter hw), ⟨hyu, hyv, hyw⟩, ?_⟩
  intro s hsub
  have hu' (z) (hz : z ∈ s) := (hsub hz).2.1
  have hv' (z) (hz : z ∈ s) : z ∈ A ∩ V := ⟨(hsub hz).1, (hsub hz).2.2.1⟩
  have hw' (z) (hz : z ∈ s) : z ∈ A ∩ W := ⟨(hsub hz).1, (hsub hz).2.2.2⟩
  have ha := chart_flat_area L hn P s
  rw [show (L.toLinearMap.domRestrict (ℝ ∙ n)ᗮ).normDet = _ from
    chartLift_plane_area he hs hy hn] at ha
  refine chart_three_factors (b := surfaceMeasure _ (L '' s))
    (c := surfaceMeasure _ ((fun z => L (p z)) '' s)) (d := surfaceMeasure E3 (p '' s))
    (chart_area_le hk ?_) (chart_area_le hk ?_)
    (chart_area_le_dist hk ?_) (chart_area_le_dist hk ?_) ha
    (chart_area_le_dist (g := id) hk ?_ |>.trans_eq ?_) ?_
  · exact fun z hz w hw => (h₁ z (hu' z hz) w (hu' w hw)).1
  · exact fun z hz w hw => (h₁ z (hu' z hz) w (hu' w hw)).2
  · exact fun z hz w hw => (h₂ z (hv' z hz) w (hv' w hw)).2
  · exact fun z hz w hw => (h₂ z (hv' z hz) w (hv' w hw)).1
  · exact fun z hz w hw => (h₃ z (hw' z hz) w (hw' w hw)).1
  · rw [image_id]
  · simpa only [image_id] using chart_area_le_dist (f := id) (g := p) (s := s) hk
      (fun z hz w hw => (h₃ z (hw' z hz) w (hw' w hw)).2)

end RemovableSingularityLean.LocalGeometry
