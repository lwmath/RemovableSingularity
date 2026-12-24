/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSheetEuler
public import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
public import RemovableSingularityLean.LocalGeometry.LogGapEquation

/-!
# The averaged equation from two stationary sheets

§2. The base measure includes its area density. The interior
margin places the full segment in the regularity domain, including the
second sheet. The two endpoint equations and absolute continuity follow
from the chart data.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ
variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {h : Plane → ℝ}

variable {G : Space × Space → ℝ} {S T Ω Λ U : Set Space} {ε m L : ℝ}

/-- No weak equations or auxiliary area hypotheses are inputs here. -/
theorem gap_averaged_of_stationary
    (hS : stationary (fun y v => G (y, v)) S Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : IsOpen s) (hX : ContDiffOn ℝ 1 X s) (hn : ContDiffOn ℝ 1 n s)
    (hh : ContDiffOn ℝ 1 h s)
    (hunit : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hframe : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s)
    (hbase : MapsTo X s S) (hgraph : MapsTo (fun x => X x + h x • n x) s T)
    (hpos : ∀ x ∈ s, 0 < h x)
    (hε : ε ≤ 1 / 10)
    (hbound : ∀ x ∈ s, h x * (1 + ‖A x‖) + ‖gapRaise (e x).symm (fderiv ℝ h x)‖ ≤ ε)
    (hU : IsOpen U)
    (hreg : ∀ y ∈ U, ∀ r : Space, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunitG : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ∀ u : Space, ⟪r, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, r) (0, u) (0, u))
    (hm : 0 < m) (hL : 0 < L)
    (hsmall : 16 * L * (5 * ε) ≤ m / 2)
    (hmargin : ∀ x ∈ s, closedBall (X x) ε ⊆ U)
    (hΩ : ∀ x ∈ s, Ω ∈ 𝓝 (X x)) (hΛ : ∀ x ∈ s, Λ ∈ 𝓝 (X x + h x • n x)) :
    let R := fun x => gapRaise (e x).symm
    let F := gapFrameDensity G X n i A
    let w := gapTestJet R h
    let P := fun x => gapP (F x) (w x)
    let B := fun x => gapB (F x) (w x)
    let c := fun x => gapC (F x) (w x)
    (∀ x ∈ s, (P x).IsSymmetric ∧
      (∀ v, m / 8 * ‖v‖ ^ 2 ≤ ⟪P x v, v⟫ ∧ ⟪P x v, v⟫ ≤ 1024 * L * ‖v‖ ^ 2) ∧
      ‖B x‖ ≤ 1024 * L * (1 + ‖A x‖) ∧ |c x| ≤ 1024 * L * (1 + ‖A x‖ ^ 2)) ∧
    ∀ ψ : Plane → ℝ, HasCompactSupport (s.domRestrict ψ) → (∃ K, LipschitzOnWith K ψ s) →
      IntegrableOn (gapWeakIntegrand R P B c h ψ) s (gapParamArea X) ∧
      (∫ x in s, gapWeakIntegrand R P B c h ψ x ∂gapParamArea X) = 0 := by
  have hb (x) (hx : x ∈ s) : h x ≤ ε := by
    have H := hbound x hx
    linarith only [H, norm_nonneg (gapRaise (e x).symm (fderiv ℝ h x)),
      mul_nonneg (hpos x hx).le (norm_nonneg (A x))]
  have ha (x) (hx : x ∈ s) : X x ∈ U :=
    hmargin x hx (mem_closedBall_self ((hpos x hx).le.trans (hb x hx)))
  have ht (x) (hx : x ∈ s) : X x + h x • n x ∈ U := by
    apply hmargin x hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hpos x hx).le, hunit x hx, mul_one]
    exact hb x hx
  have hw := gap_sheet_euler hS hT hG hs hX hn hh hunit hi hdX hdn hframe he hA hbase hgraph
    hpos hε hbound (fun x hx v hv => (hreg _ (ha x hx) v hv).of_le (by decide))
    (fun x hx v hv => (hreg _ (ht x hx) v hv).of_le (by decide)) hΩ hΛ
  exact gap_averaged_euler (R := fun x => gapRaise (e x).symm) (A := A) (h := h)
    hU (fun y _ r t ht => by rw [hG, abs_of_pos ht]) hreg hunitG hell hm hL hε hsmall
    hs (gapParamArea_ac X s) hmargin hunit hi (fun x hx => (hpos x hx).le) hbound
    (fun η hc hd => (hw η hc hd).1) (fun η hc hd => (hw η hc hd).2)

end RemovableSingularityLean.LocalGeometry
