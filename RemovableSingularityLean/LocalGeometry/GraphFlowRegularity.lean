/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphDifferentialLimit
public import RemovableSingularityLean.LocalGeometry.GraphFlowApproximation
public import RemovableSingularityLean.LocalGeometry.FlowDifferentialLimit


/-!
# Identifying the derivative on a C² graph

§2. Uniform convergence supplies the derivative for any chosen
family of limiting Jacobi maps. At one initial state the frame and the
Jacobi pair can be prescribed independently of all other states.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Phase" => E × E
local notation "Frame" => E →L[ℝ] E
local notation "Op" => (E × E) →L[ℝ] (E × E)

variable {K L U : Set E} {W B M : Set (E × E)} {T R C : ℝ} {u : E → ℝ} {f : ℕ → E → ℝ}
  {Φ : ℕ → ℝ → (E × E) → E × E} {Ψ : ℝ → (E × E) → E × E}
local notation "I" => Icc (-R) R

theorem contDiffOn_graphFlow_limit
    (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hL : IsCompact L)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h1 : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) atTop K)
    (h2 : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) atTop K)
    (hC : 1 ≤ C) (hBnd : GraphBounds C K L u) (hBi : ∀ i, GraphBounds C K L (f i))
    (hr : 0 < R) (hW : IsOpen W)
    (h0 : ∀ i, ∀ x ∈ W, Φ i 0 x = x)
    (hz : ∀ i, ∀ x ∈ W, IsIntegralCurveOn (fun s => Φ i s x) (fun _ => graphSpray (f i)) I)
    (hm : ∀ i, ∀ x ∈ W, MapsTo (fun s => Φ i s x) I (K ×ˢ L))
    (hc : ∀ x ∈ W, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => graphSpray u) I)
    (hs : ∀ x ∈ W, MapsTo (fun s => Ψ s x) I (K ×ˢ L))
    (hconv : TendstoUniformlyOn (fun i => Function.uncurry (Φ i)) (Function.uncurry Ψ)
      atTop (I ×ˢ W)) :
    ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo (-R) R ×ˢ W) ∧
    (∀ x ∈ W, ∀ (P : ℝ → Frame) (Y : ℝ → Op),
        IsGraphParallel u (fun s => Ψ s x) P R →
        IsGraphJacobi u (fun s => Ψ s x) P Y R →
        ∀ t ∈ Ioo (-R) R, HasFDerivAt (Ψ t)
          (graphVariation u (fun s => Ψ s x) P Y t) x) := by
  classical
  have hV : ContinuousOn (graphSpray u) (K ×ˢ L) :=
    (continuousOn_graphSpray ho hu).mono (Set.prod_mono hKU (subset_univ _))
  have hΦ (i : ℕ) := contDiffOn_graphFlow hr hW (hf i) (h0 i) (hz i)
  have hreg (Q : Phase → ℝ → Frame) (Z : Phase → ℝ → Op)
      (hq : ∀ x ∈ W, IsGraphParallel u (fun s => Ψ s x) (Q x) R)
      (hj : ∀ x ∈ W, IsGraphJacobi u (fun s => Ψ s x) (Q x) (Z x) R) :=
    contDiffOn_of_flow_differential_limit
      (D := fun t x => graphVariation u (fun s => Ψ s x) (Q x) (Z x) t)
      hW hV hc hs hΦ hconv
      (tendstoUniformlyOn_graphFlow_fderiv hd ho hu hK hKU hL hf h1 h2 hC hBnd hBi
        hr hW h0 hz hm hc hs hconv hq hj)
  have hex (x : Phase) (hx : x ∈ W) :=
    exists_graph_variation ho hu hr.le (hc x hx) (fun _ ht => hKU (hs x hx ht).1)
  choose! Q Z hq hj _ using hex
  refine ⟨(hreg Q Z hq hj).2, ?_⟩
  intro x hx P Y hp hy t ht
  have hp' (y : Phase) (hy' : y ∈ W) :
      IsGraphParallel u (fun s => Ψ s y) (Function.update Q x P y) R := by
    by_cases h : y = x
    · subst y
      simpa only [Function.update_self] using hp
    · rw [Function.update_of_ne h]
      exact hq y hy'
  have hy' (y : Phase) (hy' : y ∈ W) :
      IsGraphJacobi u (fun s => Ψ s y) (Function.update Q x P y) (Function.update Z x Y y) R := by
    by_cases h : y = x
    · subst y
      simpa only [Function.update_self] using hy
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact hj y hy'
  simpa only [Function.update_self] using
    (hreg (Function.update Q x P) (Function.update Z x Y) hp' hy').1 t ht x hx

end RemovableSingularityLean.LocalGeometry
