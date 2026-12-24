/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.OneSidedCurvature.TubeSlabScalar
import RemovableSingularityLean.OneSidedCurvature.TubeWallReference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel

/-!
# Matching the two wall graphs in the same disk units

§4. The lower graph is exactly the vertical foot of the
upper graph. In disk units the difference of the two scalar
functions is the physical height divided by the common radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_matched {S U : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {w : E3 → ℝ} {p : Plane} {t : ℝ} {u : Plane → E3}
    (ho : IsOpen U) (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪n,y⟫ • n))
    (hd : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪n,y⟫ • n)‖ ≤ 1)
    (hfoot : ∀ y ∈ S, y + (-graphHeight n w y) • n ∈ U) (ht : 0 < t)
    (hg : ∀ y ∈ ball p t, u y ∈ S ∧ i.toContinuousLinearMap.adjoint (u y) = y ∧
      u '' ball p t ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) :
    let S₀ := {y ∈ U | graphHeight n w y = 0}
    embedded_surface S₀ ∧ ∃ v v₀ : Plane → ℝ,
      tubeWallUnit S (i p) n t i v ∧ tubeWallUnit S₀ (i p) n t i v₀ ∧
      ∀ y ∈ ball 0 1, p + t • y ∈ ball p t ∧
        i p + t • (i y + v y • n) = u (p + t • y) ∧
        t * (v y - v₀ y) = graphHeight n w (u (p + t • y)) := by
  intro S₀
  let D := ball p t
  let P := i.toContinuousLinearMap.adjoint
  let g := fun y => i y + w (i y) • n
  have hsplit (y) (hy : y ∈ D) : i y = u y - ⟪n,u y⟫ • n := by
    have h := white_projection_split hn hi (u y)
    rwa [(hg y hy).2.1] at h
  have href' (y) (hy : y ∈ D) : i y + w (i y) • n ∈ U := by
    have h := hfoot (u y) (hg y hy).1
    unfold graphHeight at h
    rw [← hsplit y hy,neg_sub,sub_smul] at h
    have h' : i y + w (i y) • n =
        u y + (w (i y) • n - ⟪n,u y⟫ • n) := by
      conv => lhs; lhs; rw [hsplit y hy]
      abel
    rwa [h']
  obtain ⟨hs₀,hg₀⟩ := tube_wall_reference ho hn hi hw hd isOpen_ball href'
  have hg' (y) (hy : y ∈ D) : P (g y) = y ∧ ContDiffAt ℝ 2 g y ∧ ‖fderiv ℝ g y‖ ≤ 2 := by
    obtain ⟨hc,hm,_⟩ := hg₀ y hy
    have he : ⟪n,g y⟫ = w (i y) := by
      unfold g
      rw [inner_add_right,(hi _).mpr ⟨y,rfl⟩,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hn,one_pow,mul_one,zero_add]
    have h₁ : ContDiffAt ℝ 2 (fun z => i z) y := i.toContinuousLinearMap.contDiff.contDiffAt
    have h₂ : ContDiffAt ℝ 2 (fun z => w (i z) • n) y := hc.smul contDiffAt_const
    refine ⟨i.injective ?_,h₁.add h₂,?_⟩
    · change i (i.toContinuousLinearMap.adjoint (g y)) = i y
      rw [white_projection_split hn hi,he]
      exact add_sub_cancel_right _ _
    · have hL : LipschitzOnWith 1 (fun z => w (i z)) D := by
        apply (convex_ball p t).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz => (hg₀ z hz).1.differentiableAt (by decide))
        intro z hz
        rw [← NNReal.coe_le_coe,coe_nnNorm,NNReal.coe_one]
        exact (hg₀ z hz).2.1
      have hG : LipschitzOnWith 2 g D := by
        refine LipschitzOnWith.of_dist_le_mul fun z hz a ha => ?_
        have h := hL.dist_le_mul z hz a ha
        rw [NNReal.coe_one,one_mul] at h
        unfold g
        refine (dist_add_add_le _ _ _ _).trans ?_
        rw [i.isometry.dist_eq,dist_eq_norm (w (i z) • n),← sub_smul,norm_smul,hn,mul_one,
          ← dist_eq_norm,NNReal.coe_ofNat,two_mul]
        exact add_le_add le_rfl h
      simpa only [NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitzOn ℝ
        (isOpen_ball.mem_nhds hy) hG
  obtain ⟨v,hc,hv,hvS,heq⟩ := tube_slab_scalar (u := u) (S := S) (p := p) hn hi ht
    (fun z hz => ⟨(hg z hz).1,(hg z hz).2.1,(hg z hz).2.2.2.1,
      (hg z hz).2.2.2.2,(hg z hz).2.2.1⟩)
  obtain ⟨v₀,hc₀,hv₀,hvS₀,heq₀⟩ := tube_slab_scalar (u := g) (S := S₀) (p := p) hn hi ht
    (fun z hz => ⟨(hg₀ z hz).2.2.1,(hg' z hz).1,(hg' z hz).2.1,
      (hg' z hz).2.2,(hg₀ z hz).2.2.2⟩)
  refine ⟨hs₀,v,v₀,⟨hc,hv,hvS⟩,⟨hc₀,hv₀,hvS₀⟩,?_⟩
  intro y hy
  have hy' : p + t • y ∈ D := by
    rw [show D = ball p t from rfl,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg ht.le]
    exact mul_lt_of_lt_one_right ht (mem_ball_zero_iff.mp hy)
  refine ⟨hy',heq y hy,?_⟩
  have he : u (p + t • y) = g (p + t • y) + (t * (v y - v₀ y)) • n := by
    rw [← heq y hy,← heq₀ y hy,← smul_smul,sub_smul]
    dsimp only
    rw [smul_add,smul_add t (i y),smul_sub]
    abel
  rw [he,graphHeight_translate hn, (show graphHeight n w (g (p + t • y)) = 0 from
    (hg₀ _ hy').2.2.1.2),zero_add]


end RemovableSingularityLean.OneSidedCurvature
