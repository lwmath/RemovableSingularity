/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import Mathlib.Tactic.Linarith

/-!
# Nonsingularity and the radial covector of a stationary fan

§5. The Jacobi comparison uses only an upper
bound for Gauss curvature. It applies along the entire fan, including
the part of a ray after it stops minimizing.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

private theorem flux_columns {L : Q →L[ℝ] E3}
    (h₁ : ⟪L (1,0),L (1,0)⟫ = 1) (h₂ : ⟪L (1,0),L (0,1)⟫ = 0)
    (h₃ : 0 < ⟪L (0,1),L (0,1)⟫) :
    Function.Injective L ∧ ∀ w, ⟪L (1,0),L w⟫ = w.1 := by
  have h (w : Q) : L w = w.1 • L (1,0) + w.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  have hrad (w : Q) : ⟪L (1,0),L w⟫ = w.1 := by
    rw [h w,inner_add_right,real_inner_smul_right,real_inner_smul_right,h₁,h₂]
    ring
  refine ⟨?_,hrad⟩
  intro u v huv
  have hfst : u.1 = v.1 := by rw [← hrad u,huv,hrad]
  rw [h u,h v,hfst,add_right_inj] at huv
  have hh := congrArg (fun z => ⟪L (0,1),z⟫) huv
  simp only [real_inner_smul_right] at hh
  exact Prod.ext hfst (mul_right_cancel₀ h₃.ne' hh)

theorem flux_immersion {S U : Set E3} {F : Q → E3 × E3} {a b z : E3} {δ d H : ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) (hF : MassFlowOn S F (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, F (0,φ) = (z, rayDirection a b φ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hH : 0 ≤ H) (hK : ∀ t ∈ Ico 0 (2*d), ∀ θ, massGauss S (F (t,θ)).1 ≤ H)
    (hsmall : H * (2*d)^2 ≤ 1 / 8) :
    ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let L := fderiv ℝ (fun y => (F y).1) q
      Function.Injective L ∧ ∀ w, ⟪(F q).2,L w⟫ = w.1 := by
  obtain ⟨j,m,hj⟩ := hF.jacobi hδ (by positivity) hs hp ho h0 ha hb hab
  rintro ⟨t,θ⟩ ht
  change t ∈ Ioo 0 (2*d) at ht
  obtain ⟨hz,hm,_,he⟩ := hj θ
  have hi : Icc 0 t ⊆ Ico 0 (2*d) := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hs' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le 2) hH).trans hsmall
  have hj' := mass_jacobi_lower hz hm (fun s h => (he s (hi h)).1)
    (fun s h => (he s (hi h)).2.1) hH (fun s h => hK s (hi h) θ) hs' t (right_mem_Icc.mpr ht.1.le)
  obtain ⟨_,_,h₁,h₂,h₃⟩ := he t ⟨ht.1.le,ht.2⟩
  have hw : 0 < j (t,θ) := (half_pos ht.1).trans_le hj'
  obtain ⟨hinj,hl⟩ := flux_columns h₁ h₂ ((sq_pos_of_pos hw).trans_eq h₃.symm)
  have hv := (hF.position ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩ θ).2.2.2.2.2
  rw [hv] at hl
  exact ⟨hinj,hl⟩

end RemovableSingularityLean.IntrinsicFlux
