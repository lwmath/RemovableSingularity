/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceChart
public import RemovableSingularityLean.LocalGeometry.LogGapOrientation
public import RemovableSingularityLean.LocalGeometry.LogGapOrtho
public import RemovableSingularityLean.LocalGeometry.LogGapShape

/-!
# One base chart for the two sheets

§2. The normal displacement is given on the surface, before
coordinates are chosen. Use a single frame and the positive sign convention
for the shape operator in both endpoint equations.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S T : Set Space} {p : Space} {F : Space → ℝ} {d : Space → Space}

/-- Local data on the positive locus. The base chart has an affine inverse,
and the height and normal reconstruct the original comparison map. -/
theorem exists_gap_sheet_data
    (hF : defines_surface_at 2 F S p) (hp : p ∈ S)
    (hd : ContDiffWithinAt ℝ 1 d S p) (hp' : d p ≠ 0)
    (hperp : ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ F y v = 0 → ⟪d y, v⟫ = 0)
    (hT : ∀ᶠ y in 𝓝[S] p, y + d y ∈ T) :
    ∃ (X : Plane → Space) (s : Set Plane) (P : Space →L[ℝ] Plane)
      (i : Plane → Plane →ₗᵢ[ℝ] Space) (e : Plane → Plane ≃L[ℝ] Plane),
      let n := fun x => NormedSpace.normalize (d (X x))
      let h := fun x => ‖d (X x)‖
      let A := gapShape n i e
      IsOpen s ∧ 0 ∈ s ∧ X 0 = p ∧ ContDiffOn ℝ 2 X s ∧ InjOn X s ∧
      (∀ x ∈ s, P (X x - p) = x) ∧ (∀ u ∈ 𝓝 (0 : Plane), X '' u ∈ 𝓝[S] p) ∧
      MapsTo X s S ∧ MapsTo (fun x => X x + h x • n x) s T ∧
      ContDiffOn ℝ 1 n s ∧ ContDiffOn ℝ 1 h s ∧ (∀ x ∈ s, 0 < h x) ∧
      (∀ x ∈ s, ‖n x‖ = 1) ∧ (∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0) ∧
      (∀ v, ContinuousOn (fun x => i x v) s) ∧
      (∀ v, ContinuousOn (fun x => (e x).symm v) s) ∧ ContinuousOn A s ∧
      (∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
        (e x).toContinuousLinearMap) x) ∧
      ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
        ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp
          (e x).toContinuousLinearMap)) x := by
  obtain ⟨X, s, P, hs, h0, hx, hX, hinj, hS, hreg, hP, hcov⟩ :=
    exists_gap_surface_chart hF hp
  obtain ⟨u, hu, h0u, hus, hn, hh, hpos, hunit, horth, hgraph⟩ :=
    exists_gap_orientation hF hd hp' hperp hT hs h0 hx hX hS
  obtain ⟨i, e, hdX, hi, he⟩ :=
    exists_gap_orthoframe hu (hX.mono hus) (fun x hx => hreg x (hus hx))
  let n := fun x => NormedSpace.normalize (d (X x))
  have hni (x) (hx : x ∈ u) (v) : ⟪n x, i x v⟫ = 0 := by
    have H := horth x hx ((e x).symm v)
    rw [(hdX x hx).fderiv] at H
    change ⟪n x, i x (e x ((e x).symm v))⟫ = 0 at H
    rwa [ContinuousLinearEquiv.apply_symm_apply] at H
  refine ⟨X, u, P, i, e, hu, h0u, hx, hX.mono hus, hinj.mono hus,
    fun x hx => hP x (hus hx), hcov, fun _ hx => hS (hus hx), hgraph, hn, hh, hpos,
    hunit, hni, hi, he, continuousOn_gapShape hu hn hi he, hdX, ?_⟩
  intro x hx
  exact hasFDerivAt_gapShape ((hn.contDiffAt (hu.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hu.eventually_mem hx).mono hunit) (hni x hx) e

end RemovableSingularityLean.LocalGeometry
