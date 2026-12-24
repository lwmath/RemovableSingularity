/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelMass
public import RemovableSingularityLean.Weights.BandHeightTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first residual and the field in annulus units

§6 and §7. Use the same nonnegative jump
coefficients for the projection, the energy and the coefficient of
the potential. The physical density D represents minus the divergence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff

private theorem band_moment_average_energy (s : Finset ℝ) (Y : ℝ → E3) (c : ℝ → ℝ)
    (P : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (hp : ∀ v, 0 ≤ P v v) (hc : ∀ y ∈ s, 0 ≤ c y) (hm : ∑ y ∈ s, c y ≤ 1) :
    let V := ∑ y ∈ s, c y • Y y
    P V V ≤ ∑ y ∈ s, c y * P (Y y) (Y y) := by
  intro V
  have h (y) (hy : y ∈ s) : c y * P (Y y) V + c y * P V (Y y) ≤
      c y * P (Y y) (Y y) + c y * P V V := by
    have hh := hp (Y y - V)
    simp only [map_sub,sub_apply] at hh
    linarith only [mul_nonneg (hc y hy) hh]
  have h₀ := Finset.sum_le_sum h
  have he : (∑ y ∈ s, c y * P (Y y) V) = P V V := by
    change _ = P (∑ y ∈ s, c y • Y y) V
    rw [map_sum P,sum_apply]
    simp only [map_smul,smul_apply,smul_eq_mul]
  have he' : (∑ y ∈ s, c y * P V (Y y)) = P V V := by
    change _ = P V (∑ y ∈ s, c y • Y y)
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,he',← Finset.sum_mul] at h₀
  linarith only [h₀,mul_le_of_le_one_left (hp V) hm]

theorem band_moment_field_energy {S : Set E3} {x : E3} {p n : E3 → E3}
    {M θ T L : ℝ} {δ : ℕ → ℝ} {i : ℕ} {F : E3 → E3 → ℝ} {s : Finset ℝ}
    {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {k : ℝ → ℝ}
    (hf : bandFrame S M δ i x p n s a) (hx : 0 < ‖x‖)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    {R C q U : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hq : -C ≤ R^2*q) (hU : 0 ≤ U)
    (D : ℝ) (V : E3) :
    let ν := gapBaseNormal S x x
    let P := joP F (x,ν)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let av := fun B : ℝ → ℝ => ∫ u, bandA k θ s 0 (fun y => a y x) m T B u ∂biasMeasure
    let H := av (fun y => P (Y y) (Y y))
    let α := av (fun _ => 1)
    let A := (R/‖x‖)^2 * H
    let Q := α * (R^2*q)
    let u := (R/‖x‖)^2 * U
    let r₁ := R^2*D - A - Q - u
    ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) →
    (∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) → ‖ν‖ = 1 →
    (∀ v, ⟪ν,v⟫ = 0 → 0 ≤ P v v) →
    ‖x‖ • V = svProj ν (∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure) →
      ⟪ν,R • V⟫ = 0 ∧ P (R • V) (R • V) ≤ A ∧ -C ≤ Q ∧ 0 ≤ u ∧
      R^2*D = A + Q + u + r₁ ∧
      (‖x‖/R)^2*r₁ = ‖x‖^2 * D - H - α*(‖x‖^2*q) - U := by
  intro ν P Y m av H α A Q u r₁ hg hh hn hp hv
  let c := fun y => bandLabelAverage s W p n a k θ T y x
  let I := s.filter (fun y => y ≠ 0)
  let Z := ∑ y ∈ I, c y • Y y
  have hp' (v) : 0 ≤ P v v := (hp _ (tube_proj_tangent hn v)).trans_eq (band_tangent_pair hg hh v v)
  obtain ⟨hc,hm⟩ := band_label_mass hf hw hk hi hs hone hθ hT hk0
  have hpos (y) (hy : y ∈ I) : 0 ≤ c y :=
    hc y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have hb : P Z Z ≤ H :=
    (band_moment_average_energy I Y c P hp' hpos hm).trans_eq
      (band_label_sum hf hw hk hi hs hone hθ hT hk0 (fun y => P (Y y) (Y y)))
  have ha : α = ∑ y ∈ I, c y := by
    have h := band_label_sum hf hw hk hi hs hone hθ hT hk0 (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one] at h
    exact h.symm
  have he : R • V = (R/‖x‖) • svProj ν Z := by
    have heq : Z = ∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure :=
      band_label_sum hf hw hk hi hs hone hθ hT hk0 Y
    rw [heq,← hv,smul_smul,div_mul_cancel₀ _ hx.ne']
  refine ⟨?_,?_,?_,mul_nonneg (sq_nonneg _) hU,?_,?_⟩
  · rw [he,real_inner_smul_right,tube_proj_tangent hn,mul_zero]
  · rw [he,map_smul P,smul_apply,smul_eq_mul,map_smul,smul_eq_mul]
    have hz : P (svProj ν Z) (svProj ν Z) = P Z Z := band_tangent_pair hg hh Z Z
    rw [hz,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  · unfold Q
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_left hq (Finset.sum_nonneg hpos),
      mul_le_of_le_one_left hC hm]
  · unfold r₁
    ring
  unfold r₁ A Q u
  field_simp

end RemovableSingularityLean.Weights