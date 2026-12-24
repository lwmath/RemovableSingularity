/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphFlowRegularity
public import RemovableSingularityLean.LocalGeometry.GraphFlowWindow


/-!
# Local C¹ dependence for the geodesic spray of a C² surface graph

§2. Choose one open neighborhood of any compact set of initial
states and a common two-sided time interval. No additional regularity of
the limiting connection is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Phase" => E × E
local notation "Frame" => E →L[ℝ] E
local notation "Op" => (E × E) →L[ℝ] (E × E)

/-- Local graph calculation. The limiting trajectories and the parallel
Jacobi data are constructed, and the differential formula holds for every
solution of the prescribed frame and Jacobi systems. -/
theorem exists_local_graph_flow {U : Set E} {u : E → ℝ} {S : Set (E × E)}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hs : IsCompact S) (hm : MapsTo Prod.fst S U) :
    ∃ (W B : Set (E × E)) (R : ℝ) (Ψ : ℝ → Phase → Phase),
      let I := Icc (-R) R
      IsOpen W ∧ S ⊆ W ∧ W ⊆ B ∧ IsCompact B ∧ MapsTo Prod.fst B U ∧ 0 < R ∧
      (∀ x ∈ W, Ψ 0 x = x) ∧
      (∀ x ∈ W, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => graphSpray u) I) ∧
      (∀ x ∈ W, MapsTo (fun s => Ψ s x) I B) ∧
      (∀ z w : ℝ → E × E, IsIntegralCurveOn z (fun _ => graphSpray u) I →
        MapsTo z I B → IsIntegralCurveOn w (fun _ => graphSpray u) I →
        MapsTo w I B → z 0 = w 0 → EqOn z w I) ∧
      ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo (-R) R ×ˢ W) ∧
      (∀ x ∈ W, ∃ (P : ℝ → Frame) (Y : ℝ → Op),
        IsGraphParallel u (fun s => Ψ s x) P R ∧ IsGraphJacobi u (fun s => Ψ s x) P Y R) ∧
      (∀ x ∈ W, ∀ (P : ℝ → Frame) (Y : ℝ → Op),
        IsGraphParallel u (fun s => Ψ s x) P R →
        IsGraphJacobi u (fun s => Ψ s x) P Y R →
        ∀ t ∈ Ioo (-R) R, HasFDerivAt (Ψ t)
          (graphVariation u (fun s => Ψ s x) P Y t) x) := by
  obtain ⟨B, M, hB, hM, hSB, hBM, hMU⟩ := exists_graph_flow_sets hs ho hm
  obtain ⟨K, L, hK, hKU, hL, hML, f, C, T, hf, _, h1, h2, hC, hBnd, hBi, hT, hex⟩ :=
    exists_graph_smooth_frames ho hu hM hMU
  obtain ⟨W, R, hW, hSW, hWB, hr, hrt, hstay⟩ := exists_graph_flow_window hs hSB hT hC
  choose! z P Y he hz hout _ _ _ _ _ using hex
  let Φ := fun i t x => z i x t
  have hBL : B ⊆ K ×ˢ L := hBM.trans (interior_subset.trans (hML.trans interior_subset))
  have hwm (i : ℕ) (x : Phase) (hx : x ∈ W) :
      MapsTo (fun s => Φ i s x) (Icc (-R) R) B := by
    have hxM := interior_subset (hBM (hWB hx))
    refine hstay (z i x) (fun t => graphSpray (f i) (z i x t))
      ((he i x hxM).symm ▸ hx) (hz i x hxM) ?_
    exact fun _ ht => (hBi i _ (hout i x hxM ht) 0 (by simp)).1
  obtain ⟨Ψ, h0, hc, hΨ, hconv, huniq⟩ := exists_graph_flow_limit (Φ := Φ)
    hd ho hu hK hKU hL hf h1 h2 hC hBi hr hrt isOpen_interior hB hBM hBL hWB
    (fun i x hx => he i x (interior_subset hx)) (fun i x hx => hz i x (interior_subset hx))
    (fun i x hx => hout i x (interior_subset hx)) hwm
  have hsub : W ⊆ M := hWB.trans (hBM.trans interior_subset)
  have hI : Icc (-R) R ⊆ Icc (-T) T := Icc_subset_Icc (neg_le_neg hrt.le) hrt.le
  obtain ⟨hreg, hder⟩ := contDiffOn_graphFlow_limit (Φ := Φ) hd ho hu hK hKU hL hf h1 h2
    hC hBnd hBi hr hW (fun i x hx => he i x (hsub hx))
    (fun i x hx => (hz i x (hsub hx)).mono hI)
    (fun i x hx => (hwm i x hx).mono_right hBL) hc
    (fun x hx => (hΨ x hx).mono_right hBL) hconv
  have hBU : MapsTo Prod.fst B U := fun _ h => hMU (interior_subset (hBM h))
  refine ⟨W, B, R, Ψ, hW, hSW, hWB, hB, hBU, hr, h0, hc, hΨ, huniq, hreg, ?_, hder⟩
  intro x hx
  obtain ⟨Q, Z, hq, hj, _⟩ := exists_graph_variation ho hu hr.le (hc x hx)
    (fun _ ht => hBU (hΨ x hx ht))
  exact ⟨Q, Z, hq, hj⟩

end RemovableSingularityLean.LocalGeometry
