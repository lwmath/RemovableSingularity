/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightSurface
public import RemovableSingularityLean.Weights.BandHeightCharts
public import RemovableSingularityLean.Weights.BandTraceEstimate
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import Mathlib.Tactic.Ring

/-!
# The field and negative divergence in the recentered frame

§6. Each weak Hessian comes with its own
orthonormal frame. Transfer the columns to one frame and apply the
mass bound once to the averaged error.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {S : Set E3} {x : E3} {p n : E3 → E3} {M θ T L : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {F : E3 → E3 → ℝ} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {k : ℝ → ℝ}

private theorem band_moment_frame_q {ν : E3} {e f : Fin 2 → E3}
    (hn : ‖ν‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪ν,e i⟫ = 0)
    (hf : Orthonormal ℝ f) (ht' : ∀ i, ⟪ν,f i⟫ = 0)
    (F : E3 → E3 → ℝ) (x : E3) (A : E3 →L[ℝ] E3) :
    joQ F (x,ν) e (fun j => A (e j)) = joQ F (x,ν) f (fun j => A (f j)) := by
  have hd := orthonormal_iff_ite.mp he
  have h₁ := jo_dual_shape hn ht ht hd hf ht' ((joP F (x,ν)).comp A) A
  have h₂ := jo_dual_shape hn ht ht hd hf ht' (fderiv ℝ (joP F) (x,ν) (ν,0)) A
  simp only [ContinuousLinearMap.comp_apply] at h₁
  rw [joQ,joQ,joR,joR,h₁,h₂]

theorem band_moment_field_trace (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    (E Z : ℝ → E3 → Fin 2 → E3) (e : Fin 2 → E3) {η U w D : ℝ} (hη : 0 ≤ η) :
    let ν := gapBaseNormal S x x
    let A := gapTangentialShape S (gapBaseNormal S x) x
    let c := bandLabelAverage s W p n a k θ T
    let h := bandHeight p a
    let P := joP F (x,ν)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let av := fun V : ℝ → ℝ => ∫ u, bandA k θ s 0 (fun y => a y x) m T V u ∂biasMeasure
    let V := ∑ y ∈ s with y ≠ 0, bandHeightField S (h y) (c y) x
    let R := ∑ y ∈ s with y ≠ 0, bandHeightDensity F S (h y) (c y) (E y) (Z y) x
    ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) →
    (∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) → ‖ν‖ = 1 →
    Orthonormal ℝ e → (∀ j, ⟪ν,e j⟫ = 0) →
    (∀ y ∈ s, y ≠ 0 → Orthonormal ℝ (E y x) ∧ (∀ j, ⟪ν,E y x j⟫ = 0) ∧
      |bandHeightResidual F x ν (E y x) (fun j => A (E y x j)) (h y) (Z y x)| ≤ η) →
    |(∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (fderiv ℝ (c y) x))) - U + w| ≤ D →
      ‖x‖ • V = svProj ν (∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure) ∧
      |‖x‖^2 * R - av (fun y => P (Y y) (Y y)) -
        av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e (fun j => A (e j))) + w - U| ≤ D + η := by
  intro ν A c h P Y m av V R hg hh hn he ht hR hcoeff
  let B := fun y j => joColumn (E y x) (Z y x) (e j)
  have heq (y) (hy : y ∈ s) (hne : y ≠ 0) :
      bandHeightResidual F x ν (E y x) (fun j => A (E y x j)) (h y) (Z y x) =
        bandHeightResidual F x ν e (fun j => A (e j)) (h y) (B y) :=
    band_height_frame hn (hR y hy hne).1 (hR y hy hne).2.1 he ht F x A (h y) (Z y x)
  constructor
  · have hav : (∑ y ∈ s with y ≠ 0, c y x • Y y) =
        ∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure :=
      band_label_sum hf hw hk hi hs hone hθ hT hk0 Y
    rw [← hav,map_sum]
    unfold V
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
    have hY : (‖x‖ / h y x) • bandTangent ν (h y) x = svProj ν (Y y) :=
      (band_height_tangent hf hx hy hne ν).2.2
    rw [map_smul,← hY,bandHeightField,smul_smul,smul_smul,← mul_div_assoc,
      ← mul_div_assoc,mul_comm ‖x‖]
  have hsum : ‖x‖^2 * R =
      ∑ y ∈ s with y ≠ 0, bandProductTrace F x ν e (fun j => A (e j)) (h y) (c y) (B y) := by
    unfold R
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
    obtain ⟨he',ht',_⟩ := hR y hy hne
    change ‖x‖^2 * (bandProductTrace F x ν (E y x) (fun j => A (E y x j)) (h y)
      (c y) (Z y x) / ‖x‖^2) = _
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')]
    unfold h
    rw [band_product_trace hg hh hn he' ht' hf hx hy hne,
      band_product_trace hg hh hn he ht hf hx hy hne,
      band_moment_frame_q hn he' ht' he ht F x A]
    exact congrArg (fun r => c y x * (‖x‖^2 * joQ F (x,ν) e (fun j => A (e j)) +
      P (Y y) (Y y) - r) - P (Y y) (bandRaise x (fderiv ℝ (c y) x))) (heq y hy hne)
  rw [hsum]
  exact band_trace_estimate hg hh hn he ht hf hx hw hk hi hs hone hθ hT hk0
    (fun j => A (e j)) B hη (fun y hy hne => (congrArg abs (heq y hy hne)).symm.trans_le
      (hR y hy hne).2.2) hcoeff

end RemovableSingularityLean.Weights