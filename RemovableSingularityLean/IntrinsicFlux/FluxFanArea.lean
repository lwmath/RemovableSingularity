/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
public import RemovableSingularityLean.OneSidedCurvature.MassBeforeCut
public import RemovableSingularityLean.OneSidedCurvature.MassArea
import RemovableSingularityLean.OneSidedCurvature.MassFanCover
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Weighted area of a minimizing fan

§5. On a σ-compact family of minimizing parameters, deleting
the final parameter of each ray gives injectivity. This deletion preserves
both the polar integral and the surface integral on the image.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ

theorem flux_fan_area {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3}
    {D : Set Q} {j : Q → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hD : IsSigmaCompact D) (hsub : D ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π)
    (he : ∀ q ∈ D, intrinsicEDist S p (A q).1 = ENNReal.ofReal q.1)
    (hj : ∀ q ∈ D, let L := fderiv ℝ (fun y => (A y).1) q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j q ^ 2 ∧ q.1/2 ≤ j q) :
    let P := fun q => (A q).1
    InjOn P (massBeforeCut D) ∧ ∀ g : E3 → ℝ≥0∞,
      (∫⁻ y in P '' D, g y ∂surfaceMeasure E3) =
        ENNReal.ofReal svAreaFactor * ∫⁻ q in D, g (P q) * ENNReal.ofReal (j q) := by
  intro P
  have hseg (q) (hq : q ∈ D) : Icc 0 q.1 ⊆ Ioo (-δ) (2*d) :=
    fun _ hr => ⟨(neg_lt_zero.mpr hδ).trans_le hr.1, hr.2.trans_lt (hsub hq).1.2⟩
  have hc (q) (hq : q ∈ D) : ContDiffAt ℝ 1 P q :=
    (hA.position (hseg q hq (right_mem_Icc.mpr (hsub hq).1.1.le)) q.2).1
  have hin : InjOn P (massBeforeCut D) := by
    have hθ : Prod.snd '' D ⊆ Ioc (-π) π := image_subset_iff.mpr fun _ h => (hsub h).2
    refine mass_injective_before_cut (z := p) hs hp ho ?_ (hinj.mono hθ) ?_
    · intro q hq
      have hspeed := mass_fan_speed (S := S) (T := q.1) (γ := fun r => P (r,q.2))
        fun r hr => by
          obtain ⟨_,hγ,hm,_,hl,_⟩ := hA.position (hseg q hq hr) q.2
          exact ⟨hγ,hm,hl⟩
      exact ⟨(hsub hq).1.1,congrArg Prod.fst (h0 q.2),hspeed.1,hspeed.2,he q hq⟩
    intro q hq
    have ht := hseg q hq (left_mem_Icc.mpr (hsub hq).1.1.le)
    have hv := (hA.position ht q.2).2.2.2.1
    rw [h0] at hv
    exact hv
  refine ⟨hin, fun g => ?_⟩
  obtain ⟨hσ,hnull⟩ := mass_before_cut hD
  have hcut : massBeforeCut D ⊆ D := fun _ h => h.1
  have hparam : D =ᵐ[volume] massBeforeCut D :=
    ae_eq_set.mpr ⟨hnull, by rw [sdiff_eq_empty.mpr hcut, measure_empty]⟩
  have himage : P '' D =ᵐ[surfaceMeasure E3] P '' massBeforeCut D := by
    refine ae_eq_set.mpr ⟨?_, by rw [sdiff_eq_empty.mpr (image_mono hcut), measure_empty]⟩
    refine mass_cut_null (z := p) (L := ∅) (a := π) hD (fun _ h => h.elim) ?_ ?_
    · rw [union_empty]
      exact fun q hq => (hc q hq).differentiableAt one_ne_zero
    rw [union_empty]
    exact subset_insert _ _
  rw [setLIntegral_congr himage, setLIntegral_congr hparam]
  refine mass_area hσ hin (fun q h => hc q h.1) ?_ ?_ g
  · intro q hq
    exact (half_pos (hsub hq.1).1.1).trans_le (hj q hq.1).2.2.2
  intro q hq
  obtain ⟨hr,hor,ha,_⟩ := hj q hq.1
  exact ⟨hr,hor,ha⟩

end RemovableSingularityLean.IntrinsicFlux
