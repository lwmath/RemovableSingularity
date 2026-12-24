/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyStable
import RemovableSingularityLean.OneSidedCurvature.TubeEnergyWindow

/-!
# The curvature defect inequality

Estimate (w:D) for compactly supported Lipschitz cutoffs. Assume a
continuous unit normal exists on each relatively compact open window.
The proof chooses one on a window containing the support.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

/-- The same constant works for all integrands with a common derivative bound. -/
theorem tube_d_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e : E3} {w ζ : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      let V := fun y => ζ y ^ 2 * d y ^ 2
      let H := fun y => (ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) * (f y ^ 2 + h y ^ 2)
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → S ⊆ U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      HasCompactSupport (S.domRestrict ζ) → (∃ K, LipschitzOnWith K ζ S) →
      IntegrableOn V S μ ∧ IntegrableOn H S μ ∧
        (∫ y in S, V y ∂μ) ≤ B₀ * (∫ y in S, H y ∂μ) := by
  obtain ⟨B₀,hB,hwnd⟩ := tube_energy_window_bound hl hL hJ₀
  refine ⟨B₀,hB,?_⟩
  intro F hb hh hf hell hjet
    S U e w ζ h f d V H ho hu he hw hd hm href hs hSU hstat hstable hn hfoot hk hLip
  obtain ⟨W,hW,hkW,hWU,hk',hz⟩ := tube_energy_window ho hSU hk
  obtain ⟨N,hN,hunit⟩ := hn W hW hkW hWU
  obtain ⟨K,hK⟩ := hLip
  obtain ⟨hV,hH,hbound⟩ := hwnd hb hh hf hell hjet ho hu he hw hd hm href hs hSU hstat hstable hW hkW hWU hN
    hunit (fun y hy => hfoot y hy.1) hk' ⟨K,hK.mono inter_subset_left⟩
  have hmeas := measurableSet_gap_surface hs
  obtain ⟨hV',heV⟩ := tube_energy_transfer (g := V) hmeas
    (fun y hy hyW => by simp [V,(hz y hy hyW).1]) hV
  obtain ⟨hH',heH⟩ := tube_energy_transfer (g := H) hmeas
    (fun y hy hyW => by simp [H,(hz y hy hyW).1,(hz y hy hyW).2]) hH
  refine ⟨hV',hH',?_⟩
  rw [heV,heH]
  exact hbound

/-- Specialization to one integrand by compactness. -/
theorem tube_d {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {S U : Set E3} {e : E3} {w ζ : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      let V := fun y => ζ y ^ 2 * d y ^ 2
      let H := fun y => (ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) * (f y ^ 2 + h y ^ 2)
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → S ⊆ U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      HasCompactSupport (S.domRestrict ζ) → (∃ K, LipschitzOnWith K ζ S) →
      IntegrableOn V S μ ∧ IntegrableOn H S μ ∧
        (∫ y in S, V y ∂μ) ≤ B₀ * (∫ y in S, H y ∂μ) := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_d_uniform hl hL hJ₀
  exact ⟨C,hC,h hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
