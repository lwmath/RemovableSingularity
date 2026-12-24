/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBranch
public import RemovableSingularityLean.IntrinsicFlux.FluxCeiling
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import Mathlib.Tactic.Linarith

/-!
# Jacobi factors and inverse charts for a short polar fan

The unit speed bound keeps the entire fan in the half ball. The same
curvature ceiling controls the Jacobi factor for every angle, including
time zero, and provides a regular inverse branch at each positive time.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

theorem flux_regular_jacobi {S U : Set E3} {p a b : E3} {d δ H : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hpos : ‖p‖ < 1 / 4) (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1 / 8)
    (hH : 0 ≤ H) (hsmall : H * (2*d)^2 ≤ 1 / 8)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hK : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ H) :
    ∃ j m : Q → ℝ,
      (∀ θ, ∀ t ∈ Ico 0 (2*d),
        let L := D (fun y => (A y).1) (t,θ)
        ⟪L (1,0),L (1,0)⟫ = 1 ∧ ⟪L (1,0),L (0,1)⟫ = 0 ∧
        ⟪L (0,1),L (0,1)⟫ = j (t,θ) ^ 2 ∧
        HasDerivAt (fun s => j (s,θ)) (m (t,θ)) t ∧ t/2 ≤ j (t,θ)) ∧
      ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
        (A q).1 ∈ closedBall (0 : E3) (1/2) ∧
        ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
          (∀ᶠ w in 𝓝 q, G (A w).1 = w) ∧
          ∀ᶠ x in 𝓝[S] (A q).1, (G x).1 ∈ Ioo 0 (2*d) ∧ (A (G x)).1 = x := by
  have hi : Ico 0 (2*d) ⊆ Ioo (-δ) (2*d) :=
    fun _ h => ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2⟩
  have hseg {t : ℝ} (ht : t ∈ Ico 0 (2*d)) : Icc 0 t ⊆ Ico 0 (2*d) :=
    fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hball (t) (ht : t ∈ Ico 0 (2*d)) (θ) : (A (t,θ)).1 ∈ closedBall (0 : E3) (1/2) := by
    have h := mass_unit_distance (γ := fun s => (A (s,θ)).1) (V := fun s => (A (s,θ)).2)
      ht.1 (fun s hu => (hA s (hi (hseg ht hu)) θ).1)
    rw [show (A (0,θ)).1 = p from congrArg Prod.fst (h0 θ)] at h
    have hdist := (edist_le_intrinsicEDist _ _ _).trans h
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff ht.1,dist_comm] at hdist
    refine mem_closedBall.mpr ((dist_triangle _ p _).trans ?_)
    rw [dist_zero_right]
    linarith only [hdist,hpos,ht.2,hd']
  have hceil (t) (ht : t ∈ Ico 0 (2*d)) (θ) : massGauss S (A (t,θ)).1 ≤ H :=
    hK _ (hA t (hi ht) θ).1.1 (hball t ht θ)
  obtain ⟨j,m,hjac⟩ := hA.jacobi hδ (mul_pos zero_lt_two hd) hs hp ho h0 ha hb hab
  refine ⟨j,m,?_,?_⟩
  · intro θ t ht
    obtain ⟨hj,hm,_,he⟩ := hjac θ
    obtain ⟨hdj,_,h₁,h₂,h₃⟩ := he t ht
    refine ⟨h₁,h₂,h₃,hdj,?_⟩
    have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2.le 2) hH).trans hsmall
    exact mass_jacobi_lower hj hm (fun s h => (he s (hseg ht h)).1)
      (fun s h => (he s (hseg ht h)).2.1) hH (fun s h => hceil s (hseg ht h) θ) hc t
      (right_mem_Icc.mpr ht.1)
  intro q hq
  have hreg := flux_immersion hs hp ho hd hδ hA h0 ha hb hab hH hceil hsmall
  obtain ⟨G,hg,hG,hleft,_,hback⟩ := flux_branch hs hp ho hδ hA hreg hq
  exact ⟨hball q.1 ⟨hq.1.le,hq.2⟩ q.2,G,hg,hG,hleft,hback.mono fun _ h => ⟨h.1,h.2.1⟩⟩

end RemovableSingularityLean.IntrinsicFlux
