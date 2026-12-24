/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.OneSidedCurvature.WeightJet
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Testing the height equation with the quotient by the shifted height

The reciprocal height is locally Lipschitz wherever the shifted height
is positive. The relative support of the numerator makes the quotient
a Lipschitz test on the whole window. The product rule holds almost
everywhere with respect to surface area.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry RemovalCriteria
open scoped ContDiff

theorem tube_height_test {S W : Set E3} {N : E3 → E3} {ψ h : E3 → ℝ} {τ : ℝ}
    (hs : embedded_surface S) (ho : IsOpen W) (hN : ContinuousOn N (S ∩ W))
    (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hk : HasCompactSupport ((S ∩ W).domRestrict ψ))
    (hlip : ∃ K, LipschitzOnWith K ψ (S ∩ W))
    (hc : ∀ x ∈ S, ContDiffAt ℝ 1 h x) (hp : ∀ x ∈ S, 0 < h x + τ) :
    let H := fun y => h y + τ
    let u := fun y => ψ y / H y
    HasCompactSupport ((S ∩ W).domRestrict u) ∧ (∃ K, LipschitzOnWith K u (S ∩ W)) ∧
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (S ∩ W), gapBaseGradient S u x =
        (H x)⁻¹ • gapBaseGradient S ψ x - (ψ x / H x ^ 2) • gapBaseGradient S h x := by
  intro H u
  let v := fun y => (H y)⁻¹
  have he : u = ψ * v := funext fun y => div_eq_mul_inv _ _
  have hH (x) (hx : x ∈ S) : ContDiffAt ℝ 1 H x := (hc x hx).add contDiffAt_const
  have hv : ∀ y ∈ S ∩ W, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v ((S ∩ W) ∩ V) := by
    intro y hy
    have h : ContDiffAt ℝ 1 v y := (hH y hy.1).inv (hp y hy.1).ne'
    obtain ⟨K,V,hV,hK⟩ := h.exists_lipschitzOnWith
    exact ⟨V,hV,K,hK.mono inter_subset_right⟩
  rw [he]
  obtain ⟨hk',hl'⟩ := (tube_product_lip hk hlip hv).1
  refine ⟨hk',hl',?_⟩
  have hprod := tube_product_jet (sv_cover hs ho hN hn) hlip hv
  filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter ho.measurableSet),
    hprod] with x hx hmul
  have hj (f) : (svJet (S ∩ W) N f x).2 = gapBaseGradient S f x :=
    congrArg Prod.snd (higher_lip_jet hs ho hx (hn x hx) f).symm
  rw [hj,hj,hj] at hmul
  have hshift : gapBaseGradient S H x = gapBaseGradient S h x := by
    simp only [H,gapBaseGradient,gapTangentialGradient,gradientWithin,fderivWithin_add_const]
  have hi : gapBaseGradient S v x =
      ((-1 : ℝ) * H x ^ ((-1 : ℝ) - 1)) • gapBaseGradient S h x := by
    rw [← hshift, show v = fun y => H y ^ (-1 : ℝ) from
      funext fun y => (Real.rpow_neg_one (H y)).symm]
    exact weight_gradient_rpow hs hx.1 ((hH x hx.1).differentiableAt one_ne_zero) (hp x hx.1)
  have hpos : 0 < H x := hp x hx.1
  have ha : ψ x * (-1 * ((H x)⁻¹ / H x)) = -(ψ x / H x ^ 2) := by
    rw [neg_one_mul,mul_neg,div_eq_mul_inv,div_eq_mul_inv,← sq,inv_pow]
  rw [hmul,hi,Real.rpow_sub_one hpos.ne',Real.rpow_neg_one,smul_smul,ha,neg_smul,
    add_comm,sub_eq_add_neg]

end RemovableSingularityLean.OneSidedCurvature
