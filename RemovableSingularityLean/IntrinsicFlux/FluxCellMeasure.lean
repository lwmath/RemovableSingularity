/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxImageError
public import RemovableSingularityLean.IntrinsicFlux.FluxFanArea
import Mathlib.Tactic.NormNum

/-!
# Surface measure and error on one minimizing cell

§5. Use the angular speed as the
density. The terminal graph and its image are both null, so the
interior defect identity suffices for measurability on the full image.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

/-- Angular speed of the polar position map. -/
@[expose] noncomputable def fluxPolarDensity (A : Q → E3 × E3) (q : Q) : ℝ :=
  ‖fderiv ℝ (fun y => (A y).1) q (0,1)‖

theorem flux_cell_measure {S P U : Set E3} {p a b : E3} {d k δ : ℝ}
    {A : Q → E3 × E3} {j : Q → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hd : 0 < d) (hk : 0 < k) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π)) :
    let J := fluxParams S P d k p A
    let X := fun q => (A q).1
    let s := fluxRadius S P d k
    let l := k * R S d p / 20
    (∀ θ ∈ Ioc (-π) π,
      (∀ t ∈ Ico 0 (2*d), let L := fderiv ℝ X (t,θ)
        ⟪L (1,0),L (1,0)⟫ = 1 ∧ ⟪L (1,0),L (0,1)⟫ = 0 ∧
        ⟪L (0,1),L (0,1)⟫ = j (t,θ) ^ 2 ∧ t/2 ≤ j (t,θ)) ∧
      ∃ T, T < 2*d ∧ (∀ t ∈ Ico 0 (2*d), s (X (t,θ)) = l + t ↔ t ≤ T) ∧
        ∀ t ∈ Ioo 0 T, fluxError S s (X (t,θ)) = fluxPolarError A l (t,θ)) →
    AEMeasurable (fluxError S s) ((μ).restrict (X '' J)) ∧
    ∀ w : E3 → ℝ≥0∞, (∫⁻ y in X '' J, w y ∂μ) =
      E svAreaFactor * ∫⁻ q in J, w (X q) * E (fluxPolarDensity A q) := by
  intro J X s l h
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have hz (θ) : (A (0,θ)).1 = p := congrArg Prod.fst (h0 θ)
  have hsub : J ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π :=
    fun _ h => ⟨⟨hl.trans h.1.1.1,h.1.1.2⟩,h.1.2⟩
  have hj (q) (hq : q ∈ J) := (h q.2 hq.1.2).1 q.1 (Ioo_subset_Ico_self (hsub hq).1)
  obtain ⟨hi,ha⟩ := flux_fan_area (j := fluxPolarDensity A) hs hp ho hδ hA h0 hinj
    (flux_params_sigma hs hp' hk hδ hA hz) hsub
    (fun q hq => flux_params_distance hs hPS hp' hk hδ hA hz hq) (fun q hq => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hj q hq
      rw [real_inner_self_eq_norm_sq] at h₃
      have hpos := (half_pos (hsub hq).1.1).trans_le h₄
      exact ⟨h₁,h₂,real_inner_self_eq_norm_sq _,
        h₄.trans_eq ((sq_eq_sq₀ (norm_nonneg _) hpos.le).mp h₃).symm⟩)
  refine ⟨flux_image_error hs hPS hp' hd hk hδ hA hz hi ?_,ha⟩
  rintro ⟨t,θ⟩ ht
  obtain ⟨_,T,hT,hstop,herr⟩ := h θ ht.1.1.2
  have hm : t ∈ Ioo l T := by
    rw [← (flux_params_slice (A := A) (P := P) (p := p) (k := k) ht.1.1.2 hT hl hstop).2]
    exact ht
  exact herr t ⟨hl.trans hm.1,hm.2⟩


end RemovableSingularityLean.IntrinsicFlux
