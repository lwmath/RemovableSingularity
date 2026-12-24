/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphLocalFlow
public import RemovableSingularityLean.LocalGeometry.GraphUniqueness
public import RemovableSingularityLean.LocalGeometry.FlowRestart
public import RemovableSingularityLean.LocalGeometry.FlowSubdivision
public import RemovableSingularityLean.LocalGeometry.FlowIteration
public import RemovableSingularityLean.LocalGeometry.GraphJacobiProduct
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Dependence along a compact geodesic segment

§2. Enlarge the initial set to the compact image of the whole lifted
segment. Use one subdivision for all target times and all nearby initial
states. Differentiating the resulting solution gives the ordered product
of the Jacobi maps, each computed in a fresh parallel frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Phase" => E × E
local notation "Frame" => E →L[ℝ] E
local notation "Op" => (E × E) →L[ℝ] (E × E)

/-- A compact segment in the chart has a C¹ solution map on a neighborhood
of the entire segment in time and of its initial state in phase space.
The formula also covers negative final times and stationary solutions. -/
theorem exists_graph_segment_flow {U : Set E} {u : E → ℝ} {T : ℝ} {z : ℝ → Phase}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (uIcc 0 T))
    (hm : ∀ t ∈ uIcc 0 T, (z t).1 ∈ U) :
    ∃ (A : Set ℝ) (N W : Set Phase) (R : ℝ) (n : ℕ) (Ψ : ℝ → Phase → Phase)
      (P : Phase → ℝ → Frame) (Z : Phase → ℝ → Op),
      let Φ := fun (t : ℝ) (y : Phase) => (Ψ (t / n))^[n] y
      IsOpen A ∧ uIcc 0 T ⊆ A ∧ IsOpen N ∧ z 0 ∈ N ∧ IsOpen W ∧ 0 < R ∧ 0 < n ∧
      (∀ y ∈ W, Ψ 0 y = y ∧
        IsIntegralCurveOn (fun s => Ψ s y) (fun _ => graphSpray u) (Icc (-R) R) ∧
        (∀ s ∈ Icc (-R) R, (Ψ s y).1 ∈ U) ∧
        IsGraphParallel u (fun s => Ψ s y) (P y) R ∧
        IsGraphJacobi u (fun s => Ψ s y) (P y) (Z y) R) ∧
      (∀ t ∈ A, t / n ∈ Ioo (-R) R ∧ ∀ y ∈ N, ∀ k < n, (Ψ (t / n))^[k] y ∈ W) ∧
      (∀ y ∈ N, Φ 0 y = y) ∧
      (∀ t ∈ uIcc 0 T, Φ t (z 0) = z t) ∧
      (∀ y ∈ N, IsIntegralCurveOn (fun t => Φ t y) (fun _ => graphSpray u) A) ∧
      (∀ t ∈ A, ∀ y ∈ N, (Φ t y).1 ∈ U) ∧
      ContDiffOn ℝ 1 (Function.uncurry Φ) (A ×ˢ N) ∧
      (∀ t ∈ A, ∀ y ∈ N, HasFDerivAt (Φ t) (graphJacobiProduct u Ψ P Z (t / n) y n) y) := by
  let D : Set (E × E) := Prod.fst ⁻¹' U
  have heq : ∀ {I : Set ℝ}, Convex ℝ I → ∀ {f g : ℝ → Phase},
      IsIntegralCurveOn f (fun _ => graphSpray u) I →
      IsIntegralCurveOn g (fun _ => graphSpray u) I →
      MapsTo f I D → MapsTo g I D → ∀ {a : ℝ}, a ∈ I → f a = g a → EqOn f g I := by
    intro I hI f g hf hg hmf hmg a ha he
    exact eqOn_graph_integralCurve hd ho hu hI hf hg (fun _ h => hmf h) (fun _ h => hmg h) ha he
  have hc := isCompact_uIcc.image_of_continuousOn hz.continuousOn
  have hm' : MapsTo Prod.fst (z '' uIcc 0 T) U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hm t ht
  obtain ⟨W, B, R, Ψ, hW, hSW, _, _, hBU, hR, h0, hsol, hstay, _, hreg, hex, hder⟩ :=
    exists_local_graph_flow hd ho hu hc hm'
  have hD (y : Phase) (hy : y ∈ W) : MapsTo (fun s => Ψ s y) (Icc (-R) R) D :=
    fun _ hs => hBU (hstay y hy hs)
  have hstep (a : ℝ) (ha : a ∈ uIcc 0 T) (b : ℝ) (hb : b ∈ uIcc 0 T)
      (hs : b - a ∈ Ioo (-R) R) : Ψ (b - a) (z a) = z b :=
    flow_restart_of_unique hR h0 hsol hD heq (convex_uIcc _ _) hz
      (fun r hr => hm r hr) ha hb (hSW (mem_image_of_mem z ha)) (Ioo_subset_Icc_self hs)
  obtain ⟨n, hn, hdiv⟩ := exists_flow_subdivision T hR
  have hgrid (t : ℝ) (ht : t ∈ uIcc 0 T) :=
    flow_iterate_on_segment hn hstep ht (hdiv t ht)
  let G := {p : ℝ × Phase | p.1 / n ∈ Ioo (-R) R ∧ ∀ k < n, (Ψ (p.1 / n))^[k] p.2 ∈ W}
  have hG : IsOpen G := isOpen_flow_steps hW hreg.continuousOn n
  have hseg : uIcc 0 T ×ˢ {z 0} ⊆ G := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    change y = z 0 at hy
    subst y
    refine ⟨hdiv t ht, fun k hk => ?_⟩
    obtain ⟨he, hmem⟩ := hgrid t ht k hk.le
    exact he.symm ▸ hSW (mem_image_of_mem _ hmem)
  obtain ⟨A, N, hA, hN, hT, hNZ, hAN⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hG hseg
  have hx : z 0 ∈ N := hNZ (mem_singleton _)
  have hav (t : ℝ) (ht : t ∈ A) (y : Phase) (hy : y ∈ N) : (t, y) ∈ G :=
    hAN ⟨ht, hy⟩
  have hvel (y : Phase) (hy : y ∈ W) (s : ℝ) (hs : s ∈ Ioo (-R) R) :=
    (hsol y hy s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hcomm (y : Phase) (hy : y ∈ W) (s : ℝ) (hs : s ∈ Ioo (-R) R) :=
    fderiv_flow_velocity hR h0 hsol hD heq hW hreg hy hs
  have hiter (t : ℝ) (ht : t ∈ A) (y : Phase) (hy : y ∈ N) :=
    contDiffAt_flow_iteration hn hW hreg hvel hcomm (t := t) (x := y)
      (hav t ht y hy).1 (hav t ht y hy).2
  choose! P Z hp hj using hex
  refine ⟨A, N, W, R, n, Ψ, P, Z, hA, hT, hN, hx, hW, hR, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨h0 y hy, hsol y hy, fun _ hs => hD y hy hs, hp y hy, hj y hy⟩
  · exact fun t ht => ⟨(hav t ht _ hx).1, fun y hy => (hav t ht y hy).2⟩
  · intro y hy
    have hy' := (hav 0 (hT left_mem_uIcc) y hy).2 0 hn
    simp only [zero_div]
    exact Function.iterate_fixed (h0 y hy') n
  · intro t ht
    have he := (hgrid t ht n le_rfl).1
    rwa [mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)] at he
  · exact fun y hy t ht => (hiter t ht y hy).2.hasDerivWithinAt
  · intro t ht y hy
    obtain ⟨hs, hall⟩ := hav t ht y hy
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have he : (Ψ (t / n))^[n] y = Ψ (t / n) ((Ψ (t / n))^[k] y) := by
      simpa only [hk] using Function.iterate_succ_apply' (Ψ (t / n)) k y
    change (Ψ (t / n))^[n] y ∈ D
    rw [he]
    exact hD _ (hall k (by omega)) (Ioo_subset_Icc_self hs)
  · exact fun p h => (hiter p.1 h.1 p.2 h.2).1.contDiffWithinAt
  · exact fun t ht y hy => hasFDerivAt_graphJacobiProduct
      (fun x h => hder x h _ _ (hp x h) (hj x h)) (hav t ht y hy).1 (hav t ht y hy).2

end RemovableSingularityLean.LocalGeometry
