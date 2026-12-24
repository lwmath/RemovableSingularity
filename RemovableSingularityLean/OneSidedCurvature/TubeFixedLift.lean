/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedLanding
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedHeight
import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import Mathlib.Tactic.Positivity

/-!
# A single normal graph covering intrinsic disks at both centers

§6. Keep both profiles, the projection and the positive
height together. The central target is the specified point on the
chosen normal ray. Its intrinsic neighborhood lies in the image.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

@[expose] def tubeFixedLift (T : Set E3) (c e : E3) (a t C K ε : ℝ) : Prop :=
  ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v H : Plane → ℝ),
    let N := fun x => e - i (gradient u x)
    let s := fun x => H x / ‖N x‖
    let P := fun x => x - s x • gradient u x
    let g := fun x => c + a • (i x + u x • e)
    let f := fun x => c + a • (i x + v x • e)
    let Y := fun x => g x + (a * H x) • normalize (N x)
    ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
    tubeWallUnit T c e a i u ∧ tubeWallUnit T c e a i v ∧
    u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t / a ∧
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) ∧
    tubeWallBounds u (4 / 5) (1 / 2) K ∧ tubeWallSmall (v - u) (3 / 4) (1 / 2) ε ∧
    g 0 = c ∧ H 0 = t / a ∧ Y 0 = c + t • e ∧
    (∀ p : E3, intrinsicEDist T c p < ENNReal.ofReal (a / 2) → ∃ z ∈ D, g z = p) ∧
    P 0 = 0 ∧ InjOn P D ∧ ball 0 (1 / 8) ⊆ P '' D ∧
    InjOn Y D ∧ f '' ball 0 (1 / 8) ⊆ Y '' D ∧
    (∀ p : E3, intrinsicEDist T (c + t • e) p < ENNReal.ofReal (a / 8) → p ∈ Y '' D) ∧
    ∀ x ∈ D, P x ∈ ball 0 1 ∧ ContDiffAt ℝ 1 P x ∧
      ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ Plane‖ ≤ ε ∧
      v (P x) = u x + s x ∧ Y x = f (P x) ∧ ContDiffAt ℝ 1 H x ∧ 0 < H x ∧
      H x ≤ ε ∧ ‖fderiv ℝ H x‖ ≤ ε ∧
      H x ≤ C * H 0 ∧ H 0 ≤ C * H x ∧
      H x ∈ Icc ((v x - u x) / 2) (6 * (v x - u x)) ∧
      (normalize (N x) = gapBaseNormal T (g x) (g x) ∨ normalize (N x) = -gapBaseNormal T (g x) (g x)) ∧
      Y x ∈ T

theorem tube_fixed_lift {T : Set E3} {c e : E3} {a t C K η ε : ℝ}
    (hT : embedded_surface T) (ha : 0 < a) (hK : 0 ≤ K) (hη : 0 < η) (hle : η ≤ ε)
    (hsmall : (1 + 2 * K) * η ≤ min (1 / 2) ε)
    (h : tubeFixedHeight T c e a t C K η) : tubeFixedLift T c e a t C K ε := by
  obtain ⟨i,u,v,H,he,hi,hu,hv,hu0,hd0,hv0,hgap,hb,hjet,hg,hH0,hy,hcore,hH⟩ := h
  have hsub : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hgrad (x) (hx : x ∈ D) : ‖gradient u x‖ ≤ 1 := by
    rw [gradient,(toDual ℝ Plane).symm.norm_map]
    exact (hgap x (hsub hx)).1.trans (by norm_num)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall
  obtain ⟨h0,hinj,hcov,hp⟩ := tube_fixed_coordinates (H := H) hη
    (fun x hx => hu.1 x (hsub hx)) hgrad
    (fun x hx => hb.1 x (ball_subset_ball (by norm_num) hx))
    (fun x hx => (tube_normal_direction hT ha he hi hu (hsub hx)).1)
    (fun x hx => ⟨(hH x hx).1,(hH x hx).2.1,(hH x hx).2.2.1,(hH x hx).2.2.2.1⟩)
    hK h₁ hd0
  obtain ⟨hY,hcover,hf⟩ := tube_fixed_landing ha he hi hu hv hu0 hd0
    (hH0.trans hv0.symm) h0 hinj hcov (fun x hx =>
      ⟨(hp x hx).1,(hp x hx).2.1,(hp x hx).2.2.1,(hH x hx).2.2.2.2.2.2.2.2⟩)
  have hjet' : tubeWallSmall (v - u) (3 / 4) (1 / 2) ε := by
    refine ⟨fun x hx => ⟨(hjet.1 x hx).1.trans hle,(hjet.1 x hx).2.1.trans hle,
      (hjet.1 x hx).2.2.trans hle⟩,?_⟩
    intro x hx y hy'
    exact (hjet.2 x hx y hy').trans (mul_le_mul_of_nonneg_right hle (by positivity))
  refine ⟨i,u,v,H,?_⟩
  intro N s P g f Y
  refine ⟨he,hi,hu,hv,hu0,hd0,hv0,hgap,hb,hjet',hg,hH0,hy,hcore,
    h0,hinj,hcov,hY,hcover,?_,?_⟩
  · intro p hdist
    apply hcover
    have hf0 : f 0 = c + t • e := by
      simp only [f,map_zero,zero_add,hv0,smul_smul,mul_div_cancel₀ _ ha.ne']
    apply tube_band_core ha (by norm_num : (0:ℝ) < 1 / 8) (by norm_num) he hi hv p
    change intrinsicEDist T (f 0) p < ENNReal.ofReal (a * (1 / 8))
    rw [hf0,mul_one_div]
    exact hdist
  intro x hx
  obtain ⟨hmem,_,hc,hd⟩ := hp x hx
  obtain ⟨hc',hpos,hh,hD,hrest⟩ := hH x hx
  exact ⟨hmem,hc,hd.trans h₂,(hf x hx).1,(hf x hx).2,hc',hpos,hh.trans hle,hD.trans hle,hrest⟩

end RemovableSingularityLean.OneSidedCurvature
