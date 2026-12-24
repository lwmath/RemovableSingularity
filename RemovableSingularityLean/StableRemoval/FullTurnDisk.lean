/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnHit
public import RemovableSingularityLean.LocalGeometry.TangentScale
public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import RemovableSingularityLean.LocalGeometry.SLScale
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The rescaled terminal disk and the location of the projection

§7. Retain the inverse chart on the intrinsic ball,
so the short connection puts the chosen projection inside the
half disk of the uniform Hessian estimate.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "R" => (1/256 : ℝ)

variable {S : Set E3} {p q n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {t d : ℝ}

theorem full_turn_disk (ht : 0 < t)
    (h : IsTangentGraphDisk S p i n u (tangentFraction 1 * t) (8 * (1/t)))
    (hq : q ∈ S) (hd : 0 ≤ d) (hd' : d < t/512)
    (hne : intrinsicEDist S p q ≤ E d) :
    ∃ (v : Plane → ℝ) (a : Plane),
      let g := fun y => i y + v y • n
      let Q := i.toContinuousLinearMap.adjoint
      let X := fun y => p + t • g y
      ‖n‖ = 1 ∧ (∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) ∧ v 0 = 0 ∧ D v 0 = 0 ∧
      a ∈ ball 0 (R/2) ∧ t*‖a‖ ≤ d ∧ X a = q ∧
      ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 v y ∧ ‖D v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧ X y ∈ S ∧
        Q (g y) = y ∧ (∀ᶠ z in 𝓝 (g y), p + t • z ∈ S → g (Q z) = z) ∧
        ‖D (D v) y‖ ≤ 54 := by
  rw [show tangentFraction 1 = R by norm_num [tangentFraction]] at h
  obtain ⟨hn,hi,hu,hd₀,hc,hs,hH,P,hP,hdec,hG,hshort⟩ := h
  let v := fun z => t⁻¹ * u (t • z)
  let a := t⁻¹ • (P q - P p)
  refine ⟨v,a,?_⟩
  intro g Q X
  have ha : t * ‖a‖ ≤ d := by
    have hu := (edist_le_intrinsicEDist _ _ _).trans hne
    rw [edist_dist,dist_comm,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff hd] at hu
    rw [← norm_smul_of_nonneg ht.le,show t • a = P q - P p from smul_inv_smul₀ ht.ne' _,
      ← map_sub]
    exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans hu
  have hspan (w) : ⟪n,w⟫ = 0 ↔ ∃ z, i z = w := by
    constructor
    · intro hw
      exact ⟨P w,by simpa only [hw,zero_smul,add_zero] using hdec w⟩
    rintro ⟨z,rfl⟩
    exact hi z
  have hX (y : Plane) : X y = tangentGraph p i n u (t • y) := by
    unfold X g tangentGraph v
    rw [map_smul,smul_add,smul_smul,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  have hball (y : Plane) : t • y ∈ ball 0 (R*t) ↔ y ∈ ball 0 R := by
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul_of_nonneg ht.le,
      mul_comm R,mul_lt_mul_iff_right₀ ht]
  have hQ (y : Plane) : Q (g y) = y := by
    apply i.injective
    rw [show i (Q (g y)) = _ from white_projection_split hn hspan (g y)]
    unfold g
    rw [inner_add_right,hi,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,
      mul_one,zero_add,add_sub_cancel_right]
  obtain ⟨h₁,_,h₂⟩ := slope_scale u 0 ht
  simp only [zero_add] at h₁ h₂
  refine ⟨hn,hspan,by simp [v,hu],?_,?_,ha,?_,?_⟩
  · rw [show D v 0 = D u (t • (0:Plane)) from h₁ 0,smul_zero,hd₀]
  · rw [mem_ball_zero_iff,← mul_lt_mul_iff_right₀ ht]
    linarith only [ha,hd']
  · rw [hX,show t • a = P q - P p from smul_inv_smul₀ ht.ne' _]
    exact (hshort _ hq (hne.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd).mpr
      (by linarith only [ht,hd'])))).2
  intro y hy
  have hy' := (hball y).mpr hy
  obtain ⟨hmem,_,_,hne',hdist⟩ := hG _ hy'
  rw [← hX] at hmem hne' hdist
  have hc' := hc.contDiffAt (isOpen_ball.mem_nhds hy')
  refine ⟨(hc'.comp (f := fun z => t • z) y (contDiffAt_id.const_smul t)).const_smul t⁻¹,
    ?_,?_,hmem,hQ y,?_,?_⟩
  · rw [show D v y = _ from h₁ y]
    exact (hs _ hy').trans (by norm_num)
  · have hb := (edist_le_intrinsicEDist _ _ _).trans_lt hdist
    rw [edist_dist,dist_comm,dist_eq_norm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
      at hb
    change ‖p + t • g y - p‖ < 4*(R*t) at hb
    rw [add_sub_cancel_left,norm_smul_of_nonneg ht.le] at hb
    rw [← mul_le_mul_iff_right₀ ht]
    linarith only [ht,hb]
  · have ht' : Tendsto (fun z : E3 => p + t • z) (𝓝 (g y)) (𝓝 (X y)) :=
      (continuous_const.add (continuous_id.const_smul t)).tendsto _
    filter_upwards [ht'.eventually (mem_nhdsWithin_iff_eventually.mp hne')] with z hz hzS
    obtain ⟨w,_,hw⟩ := hz hzS
    let j := t⁻¹ • w
    have he : X j = p + t • z := by
      rw [hX,show t • j = w from smul_inv_smul₀ ht.ne' _]
      exact hw
    have he' : g j = z := smul_right_injective E3 ht.ne' (add_left_cancel he)
    rw [← he',hQ]
  · refine (h₂ y).trans_le ((mul_le_mul_of_nonneg_left (hH _ hy') ht.le).trans ?_)
    rw [mul_left_comm,mul_one_div,div_self ht.ne']
    norm_num

end RemovableSingularityLean.StableRemoval
