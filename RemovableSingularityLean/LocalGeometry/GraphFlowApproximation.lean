/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphFlowDifferential
public import RemovableSingularityLean.LocalGeometry.SmoothJoint
public import RemovableSingularityLean.LocalGeometry.SmoothFlowLaw
public import RemovableSingularityLean.LocalGeometry.FlowExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Existence and uniqueness for the limiting graph spray

§2. Compare on a compact set B strictly inside the domain M of
the smooth flows. Smoothness and the flow law hold on a larger open time
interval. The common differential bound comes from the Jacobi maps.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


variable {K L U : Set E} {W B M : Set (E × E)} {T R C : ℝ} {u : E → ℝ} {f : ℕ → E → ℝ}
  {Φ : ℕ → ℝ → (E × E) → E × E} {Ψ : ℝ → (E × E) → E × E}
local notation "I" => Icc (-R) R
local notation "J" => Icc (-T) T

/-- Smooth solution families of the graph spray are jointly smooth. -/
theorem contDiffOn_graphFlow (hT : 0 < T) (hM : IsOpen M) (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ x ∈ M, Ψ 0 x = x)
    (hz : ∀ x ∈ M, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => graphSpray u) J) :
    ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Ioo (-T) T ×ˢ M) :=
  contDiffOn_ode_flow hT hM (contDiff_graphSpray hu) h0
    (fun x hx t ht => (hz x hx t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))

/-- The uniform differential bound, the flow law, and the smoothness required
by the comparison are consequences of the smooth graph equations. -/
theorem exists_graph_flow_limit
    (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hL : IsCompact L)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) atTop K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) atTop K)
    (hC : 1 ≤ C) (hBnd : ∀ i, GraphBounds C K L (f i))
    (hr : 0 < R) (hrt : R < T) (hM : IsOpen M)
    (hB : IsCompact B) (hBM : B ⊆ M) (hBL : B ⊆ K ×ˢ L) (hW : W ⊆ B)
    (h0 : ∀ i, ∀ x ∈ M, Φ i 0 x = x)
    (hz : ∀ i, ∀ x ∈ M, IsIntegralCurveOn (fun s => Φ i s x) (fun _ => graphSpray (f i)) J)
    (hm : ∀ i, ∀ x ∈ M, MapsTo (fun s => Φ i s x) J (K ×ˢ L))
    (hw : ∀ i, ∀ x ∈ W, MapsTo (fun s => Φ i s x) I B) :
    ∃ Ψ : ℝ → (E × E) → E × E, (∀ x ∈ W, Ψ 0 x = x) ∧
      (∀ x ∈ W, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => graphSpray u) I) ∧
      (∀ x ∈ W, MapsTo (fun s => Ψ s x) I B) ∧
      TendstoUniformlyOn (fun i => Function.uncurry (Φ i)) (Function.uncurry Ψ)
        atTop (I ×ˢ W) ∧
      (∀ z w : ℝ → E × E, IsIntegralCurveOn z (fun _ => graphSpray u) I →
        MapsTo z I B → IsIntegralCurveOn w (fun _ => graphSpray u) I →
        MapsTo w I B → z 0 = w 0 → EqOn z w I) := by
  have hT := hr.trans hrt
  have hsub : I ⊆ Ioo (-T) T := Icc_subset_Ioo (neg_lt_neg hrt) hrt
  have hJT : I ⊆ J := hsub.trans Ioo_subset_Icc_self
  have hV : ContinuousOn (graphSpray u) B :=
    (continuousOn_graphSpray ho hu).mono (hBL.trans (Set.prod_mono hKU (subset_univ _)))
  have hlim := (tendstoUniformlyOn_graphSpray ho hK hKU hL hu h1 h2).2.mono hBL
  have hinit (i : ℕ) (x : E × E) (hx : x ∈ B) := h0 i x (hBM hx)
  have hvel (i : ℕ) (x : E × E) (hx : x ∈ B) :
      HasDerivAt (fun s => Φ i s x) (graphSpray (f i) x) 0 := by
    have hc := (hz i x (hBM hx) 0 ⟨neg_nonpos.mpr hT.le, hT.le⟩).hasDerivAt
      (Icc_mem_nhds (neg_lt_zero.mpr hT) hT)
    simpa only [hinit i x hx] using hc
  have hlaw (i : ℕ) (t : ℝ) (ht : t ∈ I) (x : E × E) (hx : x ∈ B) :=
    eventually_smooth_flow_law hT hM (contDiff_graphSpray (hf i)) (h0 i) (hz i)
      (hsub ht) (hBM hx)
  have hdiff (i : ℕ) (t : ℝ) (ht : t ∈ I) (x : E × E) (hx : x ∈ B) :
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (t, x) :=
    ((contDiffOn_graphFlow hT hM (hf i) (h0 i) (hz i)).contDiffAt
      ((isOpen_Ioo.prod hM).mem_nhds ⟨hsub ht, hBM hx⟩)).differentiableAt (by simp)
  have hb (i : ℕ) (t : ℝ) (ht : t ∈ I) (x : E × E) (hx : x ∈ B) :=
    graphFlow_derivative_bound hd (hf i) hM (hBM hx) (h0 i) (hz i) hC (hBnd i)
      (hm i x (hBM hx)) (hJT ht)
  have hpos : 0 ≤ C * (C * Real.exp (C * T)) := by positivity
  obtain ⟨Ψ, he, hc, hstay, hconv⟩ := exists_flow_of_uniform_field_approximation
    hpos hr hB hV hlim hinit hvel hlaw hdiff hb hW
    (fun i x hx => (hz i x (hBM (hW hx))).mono hJT) hw
  exact ⟨Ψ, he, hc, hstay, hconv, fun _ _ =>
    integralCurve_eq_of_flow_approximation hpos hr.le hlim hinit hvel hlaw hdiff hb⟩

end RemovableSingularityLean.LocalGeometry
