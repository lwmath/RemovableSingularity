/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHPoint
public import RemovableSingularityLean.LocalGeometry.NHWeakRule
import RemovableSingularityLean.LocalGeometry.NHDominated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak differentiation of a component of the signed height

§2. The terms without a small coefficient are controlled by
the difference of the target Hessian at two points and the vertical
gap Hessian. The normal components need only weak second derivatives.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Hess" => E →L[ℝ] E →L[ℝ] ℝ

/-- Differentiate the i-th component in direction j. The constant
is fixed before the height, the fields, and the two indices. -/
theorem nh_second_entry {r H K M : ℝ} {q : ℝ≥0∞}
    (hr : 0 < r) (hq : 1 ≤ q) (hq' : q ≠ ∞)
    (hH : 0 < H) (hK : 0 < K) (hM : 0 < M) :
    ∃ J : ℝ, 0 < J ∧ ∀ b : ℝ, 0 < b → K*b ≤ 1 →
    ∀ (i j : Fin 2) (u v t a : E → ℝ) (N G : E → E) (B : E → ℝ),
      let U := ball (0 : E) r
      let μ := volume.restrict U
      let g := fun x => t x • N x
      let X := fun x => D (D v) (x + g x) - D (D v) x
      let Y := fun x => D (D (v-u)) x (e j) (e i)
      (∀ x ∈ closedBall (0 : E) r, nhPoint u v t N a H K b x) →
      MemLp X q μ → MemLp Y q μ → lpNorm X q μ ≤ M*b → lpNorm Y q μ ≤ M*b →
      MemLp G q μ → MemLp B q μ → lpNorm G q μ ≤ M → lpNorm B q μ ≤ M →
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x in U, φ x • G x) = -(∫ x in U, D φ x (e j) • D N x (e i)) ∧
        (∫ x in U, φ x * B x) = -(∫ x in U, D φ x (e j) * D a x (e i))) →
      ∃ T : E → ℝ, nhWeakDisk r q (e j) (fun x => D t x (e i)) T ∧
        lpNorm T q μ ≤ J*b := by
  let I := 4*(H+(H+2*H))
  have hI : 0 < I := by unfold I; positivity
  obtain ⟨L,hL,hdom⟩ := nh_dominated (r := r) (F := Hess) hq hM
    (by positivity : 0 < 2*H*K+(H*K+K)*I)
  let C := M + L + 2*(H*K+K) + 2*K + (2*K+K*I) + 1 + 2*H
  have hC : 0 < C := by unfold C; positivity
  have hmajor : M ≤ C ∧ L ≤ C ∧ 2*(H*K+K) ≤ C ∧ 2*K ≤ C ∧ 2*K+K*I ≤ C ∧
      1 ≤ C ∧ 2*H ≤ C ∧ H ≤ C := by
    unfold C
    have h₁ := mul_pos hH hK
    have h₂ := mul_pos hK hI
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hMC,hLC,hfC,haC,hdaC,hPC,hdPC,hHC⟩ := hmajor
  obtain ⟨J,hJ,hrule⟩ := nh_weak_rule hr hq hq' hC
  refine ⟨J,hJ,?_⟩
  intro b hb hs i j u v t a N G B U μ g X Y hd hX hY hX' hY' hG hB hG' hB' hw
  let P := fun x => D v (x + g x)
  let k := fun x => (a x - P x (N x))⁻¹
  let f := fun x => k x * (P x - D u x) (e i)
  let A := fun x => k x * t x
  let W := fun x => D N x (e i)
  let d := fun x => D a x (e i)
  have he (x) (hx : x ∈ closedBall (0 : E) r) :=
    nh_point hH hK hb hs (hd x hx) ((e).orthonormal.1 i) ((e).orthonormal.1 j)
  have hW : ContinuousOn W (closedBall 0 r) := by
    intro x hx
    have h := (hd x hx).2.2.2.2.1.fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hd' : ContinuousOn d (closedBall 0 r) := by
    intro x hx
    have h := (hd x hx).2.2.2.2.2.1.fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hf' : lpNorm (fun x => D f x (e j)) q μ ≤ C*b := by
    refine le_trans (hdom hb ?_ hX hY hX' hY' ?_) (mul_le_mul_of_nonneg_right hLC hb.le)
    · intro x hx
      have h := (he x hx).1.fderiv_right (m := 0) (by decide)
      exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    · intro x hx
      obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := he x (ball_subset_closedBall hx)
      exact h
  have hresult := hrule b hb j f A d P W G B (by
    intro x hx
    obtain ⟨hf,hf₀,ha,ha₀,hda,hp,hp₀,hdp,hW₀,hd₀,_⟩ := he x hx
    exact ⟨hf,hf₀.trans (mul_le_mul_of_nonneg_right hfC hb.le),ha,
      ha₀.trans (mul_le_mul_of_nonneg_right haC hb.le),
      hda.trans (mul_le_mul_of_nonneg_right hdaC hb.le),hp,hp₀.trans hPC,
      hdp.trans hdPC,hW₀.trans hHC,hd₀.trans hHC⟩)
    hW hd' hG hB (hG'.trans hMC) (hB'.trans hMC) hw hf'
  obtain ⟨T,hm,hl,ht⟩ := hresult
  refine ⟨T,⟨?_,hm,?_⟩,hl⟩
  · intro x hx
    have h := (hd x hx).2.2.2.1.fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  intro φ hφ hc hφs
  rw [ht φ hφ hc hφs]
  apply congrArg Neg.neg
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,heq⟩ := he x (ball_subset_closedBall hx)
  exact congrArg (D φ x (e j) * ·) heq.symm

end RemovableSingularityLean.OneSidedCurvature
