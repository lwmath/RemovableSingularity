/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVAreaImage
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Continuity of the plane pushforward

§2. Continuity of the area vector on the unit bundle suffices for
continuity of both the image plane and the two-dimensional Jacobian. Passing
to unoriented planes uses the quotient topology and no normal selection.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped InnerProductSpace RealInnerProductSpace

open Bundle NormedSpace
open scoped Bundle ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

open FiberBundle Filter Topology
local notation "T" => TangentBundle I₃ N
variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

private theorem av_norm_continuous : Continuous (fun q : T => ‖q.2‖) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  have hd : MDifferentiable (I₃).tangent (I₃).tangent (id : T → T) := mdifferentiable_id
  simp_rw [norm_eq_sqrt_real_inner]
  exact (MDifferentiable.inner_bundle (b := fun q : T => q.1)
    (v := fun q => q.2) (w := fun q => q.2) hd hd).continuous.sqrt

private theorem av_continuous_normalize {α : Type*} [TopologicalSpace α]
    {f : α → T} (hf : Continuous f) (hn : ∀ a, (f a).2 ≠ 0) :
    Continuous (fun a => (⟨(f a).1,normalize (f a).2⟩ : T)) := by
  have hc : Continuous (fun a => ‖(f a).2‖⁻¹) :=
    (av_norm_continuous.comp hf).inv₀ (fun a => norm_ne_zero_iff.mpr (hn a))
  rw [continuous_iff_continuousAt]
  intro a
  let τ := trivializationAt E3 (fun y : N => TangentSpace I₃ y) (f a).1
  obtain ⟨hb,hv⟩ := (continuousAt_totalSpace E3 f).mp (hf.continuousAt (x := a))
  rw [continuousAt_totalSpace]
  refine ⟨hb, (hc.continuousAt.smul hv).congr_of_eventuallyEq ?_⟩
  have ha : (f a).1 ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ _
  filter_upwards [hb.eventually (τ.open_baseSet.mem_nhds ha)] with x hx
  change (τ ⟨(f x).1, ‖(f x).2‖⁻¹ • (f x).2⟩).2 = ‖(f x).2‖⁻¹ • (τ (f x)).2
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hx, map_smul,
    Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx]

theorem av_continuous (φ : N → N) (hi : ∀ x, Function.Bijective (mfderiv I₃ I₃ φ x))
    (hc : Continuous (fun p : AVUnit N =>
      (⟨φ p.val.1,avArea (mfderiv I₃ I₃ φ p.val.1) p.val.2⟩ : T))) :
    Continuous (avImage φ) ∧ Continuous (avJac φ) := by
  have hn := av_continuous_normalize hc (fun p => avArea_ne_zero (hi _) p.property)
  constructor
  · apply continuous_coinduced_dom.mpr
    convert av_forget_continuous.comp
      (hn.subtype_mk fun p => norm_normalize (avArea_ne_zero (hi _) p.property)) using 1
    exact funext fun p => av_image_forget φ p (hi _)
  · apply continuous_coinduced_dom.mpr
    convert av_norm_continuous.comp hc using 1
    exact funext fun p => avJac_forget φ p (hi _)

end RemovableSingularityLean.LocalGeometry
