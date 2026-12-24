/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallRemove
public import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.OneSidedCurvature.TubeSlabGerm
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.Foundations.Extension

/-!
# Surface hypotheses through successive wall restrictions

§4. Restrict over the new base and below the new
upper face. The foot of every remaining point stays in the new
window. The new surface has its own normals and variation tests.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The properties of the current surface used again at the next step. -/
@[expose] def tubeWallStage (F : E3 → E3 → ℝ) (S U : Set E3) (e : E3)
    (h : E3 → ℝ) : Prop :=
  let V := U ∩ {y | 0 < h y}
  stationary F {y ∈ U | h y = 0} U ∧ embedded_surface S ∧ proper_in S V ∧
  (∀ x ∈ closure S ∩ U, h x ≠ 0) ∧ stationary F S V ∧ stable F S V ∧
  (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
    ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
      ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) ∧
  (∀ y ∈ S, y + (-h y) • e ∈ U)

theorem tube_wall_next {F : E3 → E3 → ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ}
    {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R Z : ℝ} (he : ‖e‖ = 1)
    (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) (ho : IsOpen U)
    (hh : ContinuousOn (graphHeight e w) U) (hR : 0 < R) (hZ : 0 < Z)
    (hμ : surfaceMeasure E3 S < ⊤) (hs : tubeWallStage F S U e (graphHeight e w)) :
    let P := i.toContinuousLinearMap.adjoint
    let h := graphHeight e w
    let T := tubeWallRemainder S P h (ball p R) Z
    let V := U ∩ P ⁻¹' ball p R ∩ {y | h y < Z}
    (∀ x ∈ T, T ∈ 𝓝[S] x) ∧ tubeWallStage F T V e h := by
  intro P h T V
  obtain ⟨href,hs,hp₀,hmiss,hstat₀,hstable₀,hor,hfoot⟩ := hs
  obtain ⟨hp,hstat,hstable⟩ := weight_lower_face ho hh hp₀ hmiss hstat₀ hstable₀
  obtain ⟨hl,ht,hpt,hst,hstab,hori⟩ := tube_wall_remove (p := p) (Z := Z) ho hs hp
    hstat hstable hor (white_projection_lipschitz i) hh hR hμ
  have hsub : T ⊆ S := fun _ hx => hx.1.1
  have hv : V ⊆ U := fun _ hx => hx.1.1
  have hpos : T ⊆ V ∩ {y | 0 < h y} := fun _ hx => ⟨hpt.1 hx,(hp₀.1 (hsub hx)).2⟩
  have hpe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self,map_zero]
  refine ⟨hl,tube_slab_reference hv href,ht,?_,?_,?_,?_,hori,?_⟩
  · have hh' := hpt.inter (show V ∩ {y | 0 < h y} ⊆ V from inter_subset_left)
    rwa [inter_eq_self_of_subset_left hpos] at hh'
  · exact fun x hx => hmiss x ⟨closure_mono hsub hx.1,hv hx.2⟩
  · exact fun X hx A ha hk hav => hst X hx A ha hk (hav.trans inter_subset_left)
  · exact fun X hx A ha hk hav => hstab X hx A ha hk (hav.trans inter_subset_left)
  · intro y hy
    refine ⟨⟨hfoot y (hsub hy),?_⟩,?_⟩
    · change P (y + (-h y) • e) ∈ ball p R
      rw [map_add,map_smul,hpe,smul_zero,add_zero]
      exact hy.1.2.1
    · change graphHeight e w (y + (-graphHeight e w y) • e) < Z
      rwa [graphHeight_translate he, add_neg_cancel]


end RemovableSingularityLean.OneSidedCurvature
