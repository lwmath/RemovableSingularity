/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentSection
import Mathlib.Tactic.Linarith

/-!
# A nearby intersection with a normal line

§5. Project along the prescribed direction. A section
on the smaller disk gives the distance bound, while the section
for the whole ball gives uniqueness on its intrinsic quarter ball.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem flux_normal_line {S K : Set E3} {y p n : E3} {R : ℝ} (hs : embedded_surface S)
    (hy : y ∈ S) (hn : ‖n‖ = 1) (hr : 0 < R) (hk : IsCompact K) (hks : K ⊆ S)
    (hi : ∀ z ∈ S, intrinsicEDist S y z < E R → z ∈ K)
    (ht : ∀ z ∈ S, intrinsicEDist S y z < E R → 31/32 ≤ tangentCosine S n z)
    (hp : dist p y < R/4) :
    (∃ t : ℝ, p + t • n ∈ S ∧ intrinsicEDist S y (p+t • n) ≤ E (8*dist p y) ∧
      |t| ≤ 9*dist p y) ∧
    ∀ t u : ℝ, p+t • n ∈ S → p+u • n ∈ S →
      intrinsicEDist S y (p+t • n) < E (R/4) →
      intrinsicEDist S y (p+u • n) < E (R/4) → t = u := by
  obtain ⟨i,P,_,hP,hdec⟩ := exists_tangent_frame hn
  have lift (r : ℝ) (hr' : 0 < r) (hle : r ≤ R) :
      ∃ F : Plane → E3, (∀ a ∈ ball 0 (r/4), F a ∈ S ∧ P (F a) - P y = a ∧
        intrinsicEDist S y (F a) < E r) ∧
        ∀ z ∈ S, intrinsicEDist S y z < E (r/4) → F (P z - P y) = z := by
    have hle' := ENNReal.ofReal_le_ofReal hle
    obtain ⟨F,_,_,hm,hshort⟩ := exists_tangentLiftSection hy hr'
      (lipschitz_tangent_projection hP y) (sub_self _) hk hks
      (fun z hz h => hi z hz (h.trans_le hle')) (by
        intro z hz h
        obtain ⟨g,b,hb,_,hL,hg,he,hl⟩ := exists_tangent_inverse hs hz hn hdec
          (ht _ hz (h.trans_le hle')) y
        exact ⟨g,b,hb,hL,hg,he,hl⟩)
    exact ⟨F,hm,hshort⟩
  constructor
  · by_cases he : p = y
    · subst p
      exact ⟨0,by simp [hy,intrinsicEDist_self hy]⟩
    have hd := dist_pos.mpr he
    let r := min R (8*dist p y)
    obtain ⟨F,hm,_⟩ := lift r (lt_min hr (mul_pos (by norm_num) hd)) (min_le_left _ _)
    have ha : P p - P y ∈ ball 0 (r/4) := by
      rw [mem_ball_zero_iff,← map_sub]
      refine ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans_lt ?_
      rw [← dist_eq_norm,lt_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      exact lt_min (by linarith only [hp]) (by linarith only [hd])
    let z := F (P p - P y)
    obtain ⟨hz,hproj,hdist⟩ := hm _ ha
    have hle : intrinsicEDist S y z ≤ E (8*dist p y) :=
      hdist.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have hzy : dist z y ≤ 8*dist p y := by
      rw [dist_comm,← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8*dist p y),← edist_dist]
      exact (edist_le_intrinsicEDist S y z).trans hle
    have hPz : P z = P p := sub_left_inj.mp hproj
    have heq : p + ⟪n,z-p⟫ • n = z := by
      have h := hdec (z-p)
      rw [map_sub,hPz,sub_self,map_zero,zero_add] at h
      rw [h,add_sub_cancel]
    refine ⟨⟪n,z-p⟫,heq.symm ▸ hz,?_,?_⟩
    · rw [heq]
      exact hle
    have h := abs_real_inner_le_norm n (z-p)
    rw [hn,one_mul,← dist_eq_norm] at h
    linarith only [h,hzy,dist_triangle z y p,dist_comm p y]
  intro t u ht' hu htd hud
  obtain ⟨F,_,hshort⟩ := lift R hr le_rfl
  have hPn : P n = 0 := by
    have h := hdec n
    rw [real_inner_self_eq_norm_sq,hn,one_pow,one_smul] at h
    apply i.injective
    rw [map_zero]
    exact add_right_cancel (h.trans (zero_add n).symm)
  have heq : p + t • n = p + u • n := by
    refine (hshort _ ht' htd).symm.trans (Eq.trans ?_ (hshort _ hu hud))
    simp only [map_add,map_smul,hPn,smul_zero]
  exact smul_left_injective ℝ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) (add_left_cancel heq)

end RemovableSingularityLean.IntrinsicFlux
