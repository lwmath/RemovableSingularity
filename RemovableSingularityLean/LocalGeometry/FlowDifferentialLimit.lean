/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import RemovableSingularityLean.LocalGeometry.FlowJoint

/-!
# Passing the spatial differential to the limiting flow

§2. After constructing the limiting trajectories, one can use
them to establish convergence of the Jacobi maps. The two uniform limits
then give joint C¹ regularity on the interior of the time interval.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W B : Set E} {T : ℝ} {Φ : ℕ → ℝ → E → E} {Ψ : ℝ → E → E}
  {V : E → E} {D : ℝ → E → E →L[ℝ] E}

local notation "I" => Icc (-T) T
local notation "O" => Ioo (-T) T

/-- Identify the spatial derivative of a given limiting solution family and
deduce joint C¹ regularity from its equation and the two uniform limits. -/
theorem contDiffOn_of_flow_differential_limit
    (ho : IsOpen W) (hV : ContinuousOn V B)
    (hz : ∀ x ∈ W, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) I)
    (hm : ∀ x ∈ W, MapsTo (fun s => Ψ s x) I B)
    (hs : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (Φ i)) (O ×ˢ W))
    (hΦ : TendstoUniformlyOn (fun i => Function.uncurry (Φ i)) (Function.uncurry Ψ)
      atTop (I ×ˢ W))
    (hd : TendstoUniformlyOn (fun i (p : ℝ × E) => fderiv ℝ (Φ i p.1) p.2)
      (Function.uncurry D) atTop (I ×ˢ W)) :
    (∀ t ∈ O, ∀ x ∈ W, HasFDerivAt (Ψ t) (D t x) x) ∧
      ContDiffOn ℝ 1 (Function.uncurry Ψ) (O ×ˢ W) := by
  have hop : IsOpen (O ×ˢ W) := isOpen_Ioo.prod ho
  have hinc : O ×ˢ W ⊆ I ×ˢ W := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hc : ContinuousOn (Function.uncurry Ψ) (O ×ˢ W) :=
    (hΦ.mono hinc).continuousOn (Eventually.of_forall fun i => (hs i).continuousOn).frequently
  have h1 (i : ℕ) : ContDiffOn ℝ 1 (Function.uncurry (Φ i)) (O ×ˢ W) :=
    (hs i).of_le (by simp)
  have hpart (i : ℕ) (t : ℝ) (ht : t ∈ O) (x : E) (hx : x ∈ W) :
      HasFDerivAt (Φ i t) ((fderiv ℝ (Function.uncurry (Φ i)) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    have hp : (t, x) ∈ O ×ˢ W := ⟨ht, hx⟩
    have h := (h1 i).differentiableOn_one.differentiableAt (hop.mem_nhds hp)
    exact h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hder (t : ℝ) (ht : t ∈ O) : ∀ x ∈ W, HasFDerivAt (Ψ t) (D t x) x := by
    have hdt : TendstoUniformlyOn (fun i => fderiv ℝ (Φ i t)) (D t) atTop W :=
      (hd.comp (fun x => (t, x))).mono (fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩)
    exact fun x hx => hasFDerivAt_of_tendstoUniformlyOn ho hdt
      (fun i y hy => (hpart i t ht y hy).differentiableAt.hasFDerivAt)
      (fun y hy => hΦ.tendsto_at (x := (t, y)) ⟨Ioo_subset_Icc_self ht, hy⟩) hx
  refine ⟨hder, contDiffOn_flow_of_spatial_derivative ho hV hz hm hc hder ?_⟩
  apply (hd.mono hinc).continuousOn
  refine (Eventually.of_forall fun i => ?_).frequently
  have hcomp := ((h1 i).continuousOn_fderiv_of_isOpen hop le_rfl).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  exact hcomp.congr fun p hp => (hpart i p.1 hp.1 p.2 hp.2).fderiv

end RemovableSingularityLean.LocalGeometry
