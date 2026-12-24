/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHProducts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hölder control of the implicit derivative

§2. The variables Q and W are respectively the shift in the target
gradient and the gradient of the vertical difference. Both scale like
the central separation, whereas the transverse factor has order one.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_assemble {H K J : ℝ} (hH : 0 < H) (hK : 0 < K) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {U : Set E} {γ b : ℝ} {a t : E → ℝ} {N : E → E} {P Q W : E → Dual},
      0 < b → b ≤ 1 →
      nhBound U γ H N → nhBound U γ H a → nhBound U γ H (D N) → nhBound U γ H (D a) →
      nhBound U γ H (fun x => P x - Q x) →
      nhBound U γ (K*b) t → nhBound U γ (K*b) W → nhBound U γ (J*b) Q →
      (∀ x ∈ U, 1/2 ≤ a x - P x (N x)) →
      (∀ x ∈ U, D t x = (a x - P x (N x))⁻¹ • (W x + Q x +
        t x • ((P x).comp (D N x) - D a x))) →
      nhBound U γ (C*b) (D t) := by
  let L := 2*(H+J)*H
  let C := 2*(2+4*(H+L))*(K+J+2*K*(L+H))
  have hl : 0 < L := by unfold L; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro U γ b a t N P Q W _ hb' hn ha hdn hda hPQ ht hw hq hpos he
  have hp : nhBound U γ (H+J) P := by
    have hu := nh_add hPQ (nh_mono hq (mul_le_of_le_one_right hJ.le hb'))
    simpa only [sub_add_cancel] using hu
  have hdiv := nh_inv (nh_sub ha (nh_apply hp hn)) hpos
  have hnum := nh_add (nh_add hw hq) (nh_smul ht (nh_sub (nh_comp hp hdn) hda))
  have h := nh_smul hdiv hnum
  have hid : 2 * (2+4*(H+L)) * (K*b+J*b+2*(K*b)*(L+H)) = C*b := by unfold C; ring
  rw [← hid]
  exact ⟨fun x hx => by rw [he x hx]; exact h.1 x hx,
    fun x hx y hy => by rw [he x hx, he y hy]; exact h.2 x hx y hy⟩

end RemovableSingularityLean.LocalGeometry
