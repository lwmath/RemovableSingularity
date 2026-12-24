/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHTarget
public import RemovableSingularityLean.LocalGeometry.NHReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the derivative into classical and weak terms

§2. The inverse transverse coefficient multiplies the
difference of the slopes. Differentiating this term exposes exactly
the two Hessian increments. All other terms are bounded pointwise.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

private theorem nh_prod {k f : E → ℝ} {x : E} {I W : ℝ} (hk : ContDiffAt ℝ 1 k x)
    (hf : ContDiffAt ℝ 1 f x) (hb : ‖k x‖ ≤ 2) (hd : ‖D k x‖ ≤ I) (hw : ‖f x‖ ≤ W)
    (z : E) (hz : ‖z‖ = 1) :
    ‖D (fun y => k y * f y) x z‖ ≤ 2 * ‖D f x z‖ + W*I := by
  change ‖D (k * f) x z‖ ≤ _
  rw [((hk.differentiableAt one_ne_zero).hasFDerivAt.mul
    (hf.differentiableAt one_ne_zero).hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul hb le_rfl (norm_nonneg _) (by norm_num))
    (mul_le_mul hw (by simpa only [hz,mul_one] using (D k x).le_of_opNorm_le hd z)
      (norm_nonneg _) ((norm_nonneg _).trans hw))

theorem nh_factors {u v t a : E → ℝ} {N g : E → E} {x : E} {H K b : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hb : 0 < b)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hz : ContDiffAt ℝ 2 v (x + g x)) (hg : ContDiffAt ℝ 1 g x)
    (ht : ContDiffAt ℝ 1 t x) (hN : ContDiffAt ℝ 1 N x) (ha : ContDiffAt ℝ 1 a x)
    (hn : ‖N x‖ ≤ 1) (hdn : ‖D N x‖ ≤ H) (hda : ‖D a x‖ ≤ H)
    (h₂ : ‖D (D v) (x + g x)‖ ≤ H) (hp : ‖D v (x+g x)‖ ≤ 1)
    (hw : ‖D v (x+g x) - D u x‖ ≤ (H*K+K)*b) (hmin : 1/2 ≤ a x - D v (x+g x) (N x))
    (hd : ‖D g x‖ ≤ K*b) (hs : K*b ≤ 1)
    (ht' : ‖t x‖ ≤ K*b) (hdt : ‖D t x‖ ≤ K*b)
    {w z : E} (hw' : ‖w‖ = 1) (hz' : ‖z‖ = 1) :
    let P := fun y => D v (y+g y)
    let k := fun y => (a y - P y (N y))⁻¹
    let I := 4*(H+(H+2*H))
    let f := fun y => k y * (P y - D u y) w
    let A := fun y => k y * t y
    ContDiffAt ℝ 1 f x ∧ |f x| ≤ 2*(H*K+K)*b ∧
    ContDiffAt ℝ 1 A x ∧ |A x| ≤ 2*K*b ∧ ‖D A x‖ ≤ (2*K+K*I)*b ∧
    ContDiffAt ℝ 1 P x ∧ ‖D P x‖ ≤ 2*H ∧
    ‖D f x z‖ ≤ 2*(‖D (D v) (x+g x) - D (D v) x‖ + |D (D (v-u)) x z w|) +
      (2*H*K+(H*K+K)*I)*b := by
  intro P k I f A
  obtain ⟨hc,hp',h₀⟩ := nh_target hu hv hz hg h₂ hd hs
  obtain ⟨hk,hk',hdk⟩ := nh_inverse_factor hc hN ha hp hn hp' hdn hda hmin
  obtain ⟨hd',he⟩ := h₀ w z hw' hz'
  have hl : ‖(P x - D u x) w‖ ≤ (H*K+K)*b := by
    simpa only [hw',mul_one] using (P x - D u x).le_of_opNorm_le hw w
  refine ⟨hk.mul hd',?_,hk.mul ht,?_,?_,hc,hp',?_⟩
  · rw [← Real.norm_eq_abs, show f x = k x * (P x - D u x) w from rfl, norm_mul,mul_assoc]
    exact mul_le_mul hk' hl (norm_nonneg _) (by norm_num)
  · rw [← Real.norm_eq_abs, show A x = k x * t x from rfl, norm_mul,mul_assoc]
    exact mul_le_mul hk' ht' (norm_nonneg _) (by norm_num)
  · have hi : 0 < I := by unfold I; positivity
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    refine (nh_prod hk ht hk' hdk ht' y hy).trans ?_
    have hl := (D t x).le_of_opNorm_le hdt y
    rw [hy,mul_one] at hl
    unfold I
    linarith only [hl]
  · refine (nh_prod hk hd' hk' hdk hl z hz').trans ?_
    unfold I
    linarith only [he]

end RemovableSingularityLean.LocalGeometry
