/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
public import RemovableSingularityLean.Weights.InitialMeasure
public import Mathlib.MeasureTheory.Function.L2Space
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Tactic.Ring

/-!
# Realizing the final pairing in radial area

§7. Apply the positive matrix root in a tangent
frame and multiply by the test. The pairing is independent of the frame.
The pointwise operator is evaluated before passing to L².
-/

public section

namespace RemovableSingularityLean.StableRemoval

open LocalGeometry OneSidedCurvature RemovalCriteria Weights MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => Fin 2 → E3

@[expose] noncomputable def radialWeighted (F : E3 → E3 → ℝ)
    (n : E3 → E3) (e : E3 → Frame) (f : E3 → ℝ) (U : E3 → E3) (x : E3) : Plane :=
  let B := higherRoot (frameHessian (F x) (n x) (e x))
  f x • WithLp.toLp 2 (B *ᵥ fun i => ⟪e x i,U x⟫)

variable {F : E3 → E3 → ℝ} {e : E3 → Frame} {n U V : E3 → E3} {f : E3 → ℝ}
  {l : ℝ} {x : E3} {S : Set E3}

theorem radial_weighted_point (hl : 0 < l)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n x))
    (hell : ∀ w, ⟪n x,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ joP F (x,n x) w w)
    (hn : ‖n x‖ = 1) (he : Orthonormal ℝ (e x)) (ht : ∀ i, ⟪n x,e x i⟫ = 0)
    (hu : ⟪n x,U x⟫ = 0) (hv : ⟪n x,V x⟫ = 0) (f : E3 → ℝ) :
    ⟪radialWeighted F n e f U x,radialWeighted F n e f V x⟫ =
      f x ^ 2 * joP F (x,n x) (U x) (V x) := by
  let P := frameHessian (F x) (n x) (e x)
  let B := higherRoot P
  obtain ⟨hs,hq⟩ := higher_frame_elliptic hg hell le_rfl he ht
  obtain ⟨hb,_,hb'⟩ := higherRoot_spec hl hs hq
  have hex (w : E3) (hw : ⟪n x,w⟫ = 0) : (∑ i, ⟪e x i,w⟫ • e x i) = w := by
    simpa only [hw,zero_smul,sub_zero] using jo_dual_expand hn ht ht (orthonormal_iff_ite.mp he) w
  have eq (u v : Fin 2 → ℝ) :
      ⟪(WithLp.toLp 2 (B *ᵥ u) : Plane),WithLp.toLp 2 (B *ᵥ v)⟫ =
        ∑ i, ∑ j, u i * (v j * P i j) := by
    have hh : B * B = P := hb'
    have h01 : B 0 1 = B 1 0 := hb.apply 1 0
    rw [EuclideanSpace.inner_toLp_toLp,← hh]
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Fin.sum_univ_two,
      Matrix.mul_apply,h01]
    ring
  unfold radialWeighted
  rw [real_inner_smul_left,real_inner_smul_right,eq,← mul_assoc,← sq]
  congr 1
  refine Eq.trans ?_ (congrArg₂ (fun u v => joP F (x,n x) u v) (hex _ hu) (hex _ hv))
  simp only [map_sum,sum_apply,map_smul,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem radial_weighted_inner (hS : MeasurableSet S) (hl : 0 < l)
    (hg : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,n x))
    (hell : ∀ x ∈ S, ∀ w, ⟪n x,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ joP F (x,n x) w w)
    (hn : ∀ x ∈ S, ‖n x‖ = 1) (he : ∀ x ∈ S, Orthonormal ℝ (e x))
    (ht : ∀ x ∈ S, ∀ i, ⟪n x,e x i⟫ = 0)
    (hu : ∀ x ∈ S, ⟪n x,U x⟫ = 0) (hv : ∀ x ∈ S, ⟪n x,V x⟫ = 0)
    (hU : MemLp (radialWeighted F n e f U) 2 (radialMeasure.restrict S))
    (hV : MemLp (radialWeighted F n e f V) 2 (radialMeasure.restrict S)) :
    ⟪hU.toLp _,hV.toLp _⟫ = ∫ x in S, f x ^ 2 * joP F (x,n x) (U x) (V x)
      ∂radialMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS,hU.coeFn_toLp,hV.coeFn_toLp] with x hx hxU hxV
  rw [hxU,hxV]
  exact radial_weighted_point hl (hg x hx) (hell x hx) (hn x hx) (he x hx) (ht x hx)
    (hu x hx) (hv x hx) f

end RemovableSingularityLean.StableRemoval
