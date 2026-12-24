/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphFlowDifferential
public import RemovableSingularityLean.LocalGeometry.GraphVariationLimit

/-!
# Convergence of the spatial differentials to the parallel Jacobi maps

§2. Choose frames on the smooth approximations and identify the
Jacobi maps with the spatial differentials before taking the uniform limit.
The conclusion holds for any choice of limiting parallel and Jacobi data.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


variable {K L U : Set E} {W B M : Set (E × E)} {T R C : ℝ} {u : E → ℝ} {f : ℕ → E → ℝ}
  {Φ : ℕ → ℝ → (E × E) → E × E} {Ψ : ℝ → (E × E) → E × E}
local notation "I" => Icc (-R) R
variable {Q : (E × E) → ℝ → E →L[ℝ] E} {Z : (E × E) → ℝ → (E × E) →L[ℝ] (E × E)}

theorem tendstoUniformlyOn_graphFlow_fderiv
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
      atTop (I ×ˢ W))
    (hq : ∀ x ∈ W, IsGraphParallel u (fun s => Ψ s x) (Q x) R)
    (hj : ∀ x ∈ W, IsGraphJacobi u (fun s => Ψ s x) (Q x) (Z x) R) :
    TendstoUniformlyOn (fun i (p : ℝ × (E × E)) => fderiv ℝ (Φ i p.1) p.2)
      (fun p => graphVariation u (fun s => Ψ s p.2) (Q p.2) (Z p.2) p.1)
      atTop (I ×ˢ W) := by
  have hf₂ (i : ℕ) : ContDiffOn ℝ 2 (f i) U := ((hf i).of_le (by simp)).contDiffOn
  have hex (i : ℕ) (x : E × E) (hx : x ∈ W) :=
    exists_graph_variation ho (hf₂ i) hr.le (hz i x hx) (fun _ ht => hKU (hm i x hx ht).1)
  choose! P Y hp hy _ using hex
  have h := tendstoUniformlyOn_graphVariation
    (a := fun i x s => Φ i s x) (b := fun x s => Ψ s x) (S := W)
    (P := P) (Q := Q) (Z := Y) (J := Z)
    ho hK hKU hL hu h1 h2 hf₂ hC hBnd hBi hr.le
    (fun i p h => hm i p.1 h.1 h.2) (fun p h => hs p.1 h.1 h.2)
    ((hconv.comp Prod.swap).mono (fun _ h => ⟨h.2, h.1⟩))
    hp hq hz hc hy hj
  refine h.congr (Eventually.of_forall fun i p h => ?_)
  exact (hasFDerivAt_graphVariation hd (hf i) hW h.2 (h0 i) (hz i)
    (hp i p.2 h.2) (hy i p.2 h.2) h.1).fderiv.symm

end RemovableSingularityLean.LocalGeometry
