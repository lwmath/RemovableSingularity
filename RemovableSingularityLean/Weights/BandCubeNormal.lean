/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubePoint
public import RemovableSingularityLean.Weights.BandHitRadius
import Mathlib.Tactic.Positivity

/-!
# The physical estimates on every normal list

§6. The preceding gradient bound on the actual hits
also controls the input in units of the central radius. This gives
the face estimate and the normal data for the comparison off the faces.
The normal defining the metric can be opposite to the one labeling the hits.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real LocalGeometry OneSidedCurvature OrderedLine MeasureTheory NormedSpace
open scoped RealInnerProductSpace ContDiff

theorem band_cube_normal {S : Set E3} {δ : ℕ → ℝ} {M θ A K c J : ℝ} {i : ℕ}
    {x : E3} {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
    {F : E3 → E3 → ℝ} {Q : E3 →L[ℝ] E3} {k : ℝ → ℝ}
    (hs : embedded_surface S) (hx : x ∈ countDomain S M δ (i+1))
    (hf : bandFrame S M δ i x p n s a)
    (hr : ∀ y ∈ s, relativeCurvatureRadius S x ≤
      2 * relativeCurvatureRadius S (bandHit p n a y x))
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hθ : 0 < θ) (hk : Continuous k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hpos : ∀ t, 0 ≤ k t) (hone : ∫ t, k t = 1) (hJ : 0 < J)
    (hA : 0 < A) (hc : c ∈ Icc (0:ℝ) 1) (hK : 0 < K) (hQ : ‖Q‖ ≤ K)
    (hY : ∀ y ∈ s, y ≠ 0 →
      relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A)
    (hZ : ∀ z ∈ countDomain S M δ i, 2 * (relativeCurvatureRadius S z * ‖bandZ S W θ z‖) ≤ A)
    (hP : ∀ v, ⟪gapBaseNormal S x x,v⟫ = 0 →
      joP F (x,gapBaseNormal S x x) v v ∈ Icc 0 (K*‖v‖^2)) :
    let L := δ (i+1)*M
    let T := bandLength L
    let g := scaledKernel k L J
    let d := relativeCurvatureRadius S x
    let ν := gapBaseNormal S x x
    let w := bandMass W x (n x)
    let Z := bandZ S W θ
    let V := fun y => Z (bandPoint x (n x) y)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let P := joP F (x,ν)
    let U := Z x - c • svProj ν (interiorAverage s w g θ T V 0)
    let E := edgeAverage s w g θ T (fun _ _ y => Q (Y y)) V 0
    0 < d ∧ (∀ y ∈ s, 0 < w y) ∧ (∀ y ∈ s, d * ‖V y‖ ≤ A) ∧
    ⟪ν,V 0⟫ = 0 ∧ 0 ≤ P (Z x) (Z x) ∧ P U U ∈ Icc 0 ((4*K*A^2)*(1/d^2)) ∧
    |E| ∈ Icc 0 ((4*K*A^2)*(1/d^2)) := by
  intro L T g d ν w Z V Y P U E
  have hn : ‖ν‖ = 1 := norm_gapBaseNormal hs hx.1.1
  have hd : 0 < d := by
    have hrx := hx.1.2.1
    exact div_pos (cappedRadius_pos hs (by positivity) hx.1.1) hrx
  have hg := continuous_scaledKernel hk L J
  have hgs := scaledKernel_support hsup hJ L
  have hm := (band_cube_recurrence hf hw hθ hg hgs).1
  have hv (y) (hy : y ∈ s) : d * ‖V y‖ ≤ A := by
    have h := hZ _ (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2.2
    have he : V y = Z (bandHit p n a y x) := by
      rw [bandHit,hf.1,hf.2.2.2.2.2.2.2.2.2.1 y hy]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hr y hy) (norm_nonneg _)).trans
      ((mul_assoc _ _ _).le.trans h)
  have he : V 0 = Z x := by simp [V,bandPoint]
  have ht (f : E3 → ℝ) : ⟪ν,gapBaseGradient S f x⟫ = 0 := by
    rw [gapBaseGradient,normalize_eq_self_of_norm_eq_one hn]
    exact tube_proj_tangent hn (gradientWithin f S x)
  have htan : ⟪ν,V 0⟫ = 0 := by
    rw [he]
    simp only [Z,bandZ,bandR,inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero]
  refine ⟨hd,hm,hv,htan,?_⟩
  have H := band_cube_point hn hm hf.2.2.2.2.2.2.2.1 hθ (show 0 < T from exp_pos _)
    hg hgs (scaledKernel_nonneg hpos hJ L) ((integral_scaledKernel hJ k L).trans hone)
    hd hA hc hK hP hQ hY hv htan
  dsimp only at H
  rw [he] at H
  exact H

end RemovableSingularityLean.Weights
