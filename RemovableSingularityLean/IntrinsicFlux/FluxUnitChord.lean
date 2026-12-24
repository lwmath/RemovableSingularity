/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import RemovableSingularityLean.IntrinsicFlux.FluxArcNormal
import RemovableSingularityLean.OneSidedCurvature.TubeEnergySign
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Linarith

/-!
# Comparing a unit geodesic to its tangent

Differentiate the tangency relation to bound the normal acceleration.
For a minimizing path only the interior velocities are needed. For a
flow ray the reference velocity may also be taken at an endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature MeasureTheory
open scoped RealInnerProductSpace

variable {S : Set E3} {γ V : ℝ → E3}

theorem flux_unit_acceleration {t : ℝ} (hs : embedded_surface S)
    (hu : ∀ᶠ u in 𝓝 t, MassUnitAt S γ V u) :
    DifferentiableAt ℝ V t ∧ ‖deriv V t‖ ≤ gapBaseCurvature S (γ t) := by
  have ht := hu.self_of_nhds
  obtain ⟨g,hg⟩ := hs _ ht.1
  have hm := hu.mono fun _ h => h.1
  have hnear := gap_local_normal_eventually hg
  obtain ⟨hc,hn,_⟩ := hnear.self_of_nhds
  obtain ⟨_,c,hV⟩ := flux_unit_normal hs hg ht hm
  obtain ⟨hN,hb⟩ := flux_arc_normal (ν := gapLocalNormal g) hs ht.2.2.1 hm
    ⟨hc.continuousAt.continuousWithinAt,tube_energy_normal hg⟩
  have ho : (fun s => ⟪(gapLocalNormal g ∘ γ) s,V s⟫) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hu,ht.2.2.1.continuousAt.eventually hnear,
      eventually_eventually_nhds.mpr hm] with s h hgs hms
    exact (flux_unit_normal hs hgs.2.2.1 h hms).1
  have hd := (hN.inner ℝ hV).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ho)
  rw [Function.comp_apply,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at hd
  refine ⟨hV.differentiableAt,?_⟩
  rw [hV.deriv,norm_smul,Real.norm_eq_abs,hn,mul_one,eq_neg_of_add_eq_zero_left hd,abs_neg]
  rw [ht.2.1,mul_one] at hb
  exact (abs_real_inner_le_norm _ _).trans (by rw [ht.2.1,mul_one]; exact hb)

theorem flux_unit_chord {u v w C : ℝ} (hs : embedded_surface S) (hc : 0 ≤ C)
    (hw : w ∈ Icc u v) (hγ : ContinuousOn γ (Icc u v))
    (hv : ContinuousWithinAt V (Icc u v) w)
    (hu : ∀ t ∈ Ioo u v, MassUnitAt S γ V t)
    (hA : ∀ t ∈ Ioo u v, gapBaseCurvature S (γ t) ≤ C) :
    ‖γ v - γ u - (v-u) • V w‖ ≤ C * (v-u)^2 := by
  have hacc (t) (ht : t ∈ Ioo u v) := flux_unit_acceleration hs
    ((isOpen_Ioo.eventually_mem ht).mono hu)
  have hvel (t) (ht : t ∈ Ioo u v) : ‖V t - V w‖ ≤ C * (v-u) := by
    have : NeBot (𝓝[Ioo u v] w) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (ht.1.trans ht.2).ne]; exact hw)
    have hlim : Tendsto V (𝓝[Ioo u v] w) (𝓝 (V w)) := hv.mono Ioo_subset_Icc_self
    refine le_of_tendsto (tendsto_const_nhds.sub hlim).norm ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs'
    refine ((convex_Ioo u v).norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (hacc r hr).1) (fun r hr => (hacc r hr).2.trans (hA r hr)) hs' ht).trans ?_
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hs'.1,hs'.2,ht.1,ht.2]
  let F := fun t => γ t - t • V w
  have hf : ContinuousOn F (Icc u v) :=
    hγ.sub (continuousOn_id.smul continuousOn_const)
  have hd (t) (ht : t ∈ Ioo u v) : HasDerivAt F (V t - V w) t := by
    have hl := (hasDerivAt_id' t).smul_const (V w)
    rw [one_smul] at hl
    exact (hu t ht).2.2.1.sub hl
  have hb := norm_sub_le_integral_of_norm_deriv_le_of_le (B := fun _ => C * (v-u))
    (hw.1.trans hw.2) hf (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun t ht => by rw [(hd t ht).deriv]; exact hvel t ht)
    intervalIntegrable_const
  unfold F at hb
  rw [sub_sub_sub_comm,← sub_smul,intervalIntegral.integral_const,smul_eq_mul] at hb
  exact hb.trans_eq (by ring)

theorem flux_flow_chord {u v w C : ℝ} (hs : embedded_surface S) (hc : 0 ≤ C)
    (hw : w ∈ Icc u v) (hu : ∀ t ∈ Icc u v, MassUnitAt S γ V t)
    (hA : ∀ t ∈ Icc u v, gapBaseCurvature S (γ t) ≤ C) :
    ‖γ v - γ u - (v-u) • V w‖ ≤ C * (v-u)^2 := by
  refine flux_unit_chord hs hc hw (fun t ht => (hu t ht).2.2.1.continuousAt.continuousWithinAt)
    ?_ (fun _ h => hu _ (Ioo_subset_Icc_self h)) (fun _ h => hA _ (Ioo_subset_Icc_self h))
  obtain ⟨_,ha,_⟩ := (hu w hw).2.2.2
  exact ha.continuousAt.continuousWithinAt

end RemovableSingularityLean.IntrinsicFlux
