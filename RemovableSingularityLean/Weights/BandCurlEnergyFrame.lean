/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDivCurl
public import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The planar estimate on an oriented tangent plane

§7. The radial kernel removes both normal components from
the divergence. Their squares are kept separately in the energy.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_curl_energy_tangent {e b n : E3} (ho : tubeCross e b = n) :
    ⟪n,e⟫ = 0 ∧ ⟪n,b⟫ = 0 := by
  simp [← ho,EuclideanSpace.inner_eq_star_dotProduct,tubeCross]

private theorem band_curl_energy_split {e b n : E3}
    (ho : tubeCross e b = n) (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hb : ‖b‖ = 1) (ht : ⟪e,b⟫ = 0)
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hrad : ∀ w, P n w = 0) (v w : E3) :
    ‖v‖^2 = ⟪v,e⟫^2 + ⟪v,b⟫^2 + ⟪n,v⟫^2 ∧
      P v w = P e w * ⟪v,e⟫ + P b w * ⟪v,b⟫ := by
  have h := tube_cross_identity e b e b v
  dsimp only at h
  rw [ho,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,real_inner_self_eq_norm_sq,hb,
    one_pow,real_inner_self_eq_norm_sq,he,one_pow,ht,real_inner_comm e b,ht] at h
  simp only [one_mul,mul_one,mul_zero,zero_mul,sub_zero] at h
  rw [real_inner_comm v e,real_inner_comm v b] at h
  have hx := sub_eq_iff_eq_add.mp h
  constructor
  · have hi := congrArg (fun u => ⟪u,v⟫) hx
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm v e,real_inner_comm v b] at hi
    rw [hi]
    ring
  · have hi := congrArg (fun u => P u w) hx
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,hrad] at hi
    rw [hi]
    ring

theorem band_curl_energy_frame {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) {e b n : E3}
    (ho : tubeCross e b = n) (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hb : ‖b‖ = 1) (ht : ⟪e,b⟫ = 0)
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hP : ‖P‖ ≤ K) (hrad : ∀ w, P n w = 0)
    (hell : ∀ w, ⟪n,w⟫ = 0 → ν * ‖w‖^2 ≤ P w w) (a z : E3) :
    ν^3 * (‖a‖^2 + ‖z‖^2) ≤ 2*K * (2*(P a e + P z b)^2 + 3*K^2*(⟪a,b⟫-⟪z,e⟫)^2) +
      ν^3 * (⟪n,a⟫^2 + ⟪n,z⟫^2) + 4*ν^2*K*(-(⟪a,e⟫*⟪z,b⟫ - ⟪a,b⟫*⟪z,e⟫)) := by
  let E : Fin 2 → E3 := ![e,b]
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => P (E j) (E i)
  have he' : ∀ i, ‖E i‖ = 1 := by
    intro i
    fin_cases i
    · exact he
    · exact hb
  have ha (i j) : |A i j| ≤ K := by
    have h := (P (E j)).le_of_opNorm_le (P.le_of_opNorm_le hP (E j)) (E i)
    rwa [Real.norm_eq_abs,he',he',mul_one,mul_one] at h
  obtain ⟨hne,hnb⟩ := band_curl_energy_tangent ho
  have hA (w : EuclideanSpace ℝ (Fin 2)) : ν * ‖w‖^2 ≤ ∑ i, ∑ j, A i j * w i * w j := by
    have hw : ‖w 0 • e + w 1 • b‖^2 = ‖w‖^2 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ht,
        norm_smul,norm_smul,he,hb,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
        EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      ring
    have h := hell (w 0 • e + w 1 • b) (by
      simp only [inner_add_right,real_inner_smul_right,hne,hnb,mul_zero,add_zero])
    rw [hw] at h
    refine h.trans_eq ?_
    simp only [Fin.sum_univ_two,map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul]
    change _ = P e e * w 0 * w 0 + P b e * w 0 * w 1 + (P e b * w 1 * w 0 + P b b * w 1 * w 1)
    ring
  obtain ⟨ha',hpa⟩ := band_curl_energy_split ho hn he hb ht hrad a e
  obtain ⟨hz',hpz⟩ := band_curl_energy_split ho hn he hb ht hrad z b
  rw [ha',hz',hpa,hpz]
  have h := band_moment_div_curl hν hK ha hA ⟪a,e⟫ ⟪z,e⟫ ⟪a,b⟫ ⟪z,b⟫
  simp only [A,E,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  linarith only [h]

end RemovableSingularityLean.Weights
