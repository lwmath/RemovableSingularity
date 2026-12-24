/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowSystem
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Orthogonality of the fan directions

§4. Differentiate the squared speed in the angle.
The acceleration is normal, so the radial pairing with the position
variation stays equal to its initial value, zero.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane
local notation "State" => E3 × E3
local notation "Q" => ℝ × ℝ

variable {S U : Set E3} {F : Q → State} {I : Set ℝ} {t θ : ℝ}

theorem MassChart.part_inner (c : MassChart S) {x u : E3} (hx : x ∈ c.X '' c.D)
    (hu : MassTangent S x u) (w : E3) : ⟪massTangentPart S x w,u⟫ = ⟪w,u⟫ := by
  let L := (fderiv ℝ c.X (c.coord x)).range
  have hm (v) (hv : MassTangent S x v) : v ∈ L := ⟨_, c.velocity hx hv⟩
  have hd (v) (hv : MassTangent S x v) : ⟪L.starProjection w,v⟫ = ⟪w,v⟫ := by
    have h := L.starProjection_inner_eq_zero w v (hm v hv)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have ht : MassTangent S x (L.starProjection w) := by
    obtain ⟨b,hb⟩ := L.starProjection_apply_mem w
    change fderiv ℝ c.X (c.coord x) b = L.starProjection w at hb
    have h := c.tangent (c.coord_mem hx).1 b
    rw [(c.coord_mem hx).2, hb] at h
    exact h
  rw [c.part_eq hx ht hd, hd u hu]

theorem MassFlowOn.tangent (hF : MassFlowOn S F I) (hI : IsOpen I) (ht : t ∈ I) (θ : ℝ) :
    MassTangent S (F (t,θ)).1 (F (t,θ)).2 :=
  ⟨_,t,rfl,(hF _ ht θ).1.2.2.1,(hI.eventually_mem ht).mono fun _ h => (hF _ h θ).1.1⟩

theorem MassFlowOn.speed_angle (hF : MassFlowOn S F I) (ht : t ∈ I) (θ : ℝ) :
    ⟪(massAngular F (t,θ)).2,(F (t,θ)).2⟫ = 0 := by
  have hθ : HasDerivAt (fun φ => (t,φ)) (0,1) θ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hW : HasDerivAt (fun φ => (F (t,φ)).2) (massAngular F (t,θ)).2 θ :=
    (((hF t ht θ).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ hθ).snd
  have h := (hW.inner ℝ hW).unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun φ => by dsimp only; rw [real_inner_self_eq_norm_sq, (hF t ht φ).1.2.1, one_pow]))
  rw [real_inner_comm (massAngular F (t,θ)).2 (F (t,θ)).2] at h
  linarith

theorem MassFlowOn.pair_initial {a b z : E3}
    (hF : MassFlowOn S F I) (hI : IsOpen I)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (ht : 0 ∈ I) (h0 : ∀ φ, F (0,φ) = (z, rayDirection a b φ)) (θ : ℝ) :
    massPair S F (0,θ) = (0, rayTransverse a b θ) := by
  have hz : (F (0,θ)).1 ∈ S := (hF 0 ht θ).1.1
  rw [h0] at hz
  obtain ⟨c,hc,_⟩ := MassChart.exists_at hs hp ho (show z ∈ S from hz)
  have h := hF.tangent hI ht (θ + Real.pi / 2)
  rw [h0, show rayDirection a b (θ + Real.pi / 2) = rayTransverse a b θ by
    simp [rayDirection, rayTransverse, Real.cos_add, Real.sin_add]] at h
  rw [massPair, massAngular, hF.angle_initial ht h0, h0]
  exact Prod.ext rfl (c.part_eq hc h fun _ _ => rfl)

theorem MassFlowOn.orthogonal {T : ℝ}
    (hF : MassFlowOn S F I) (hI : IsOpen I)
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hT : 0 ≤ T) (hsub : Icc 0 T ⊆ I) (θ : ℝ) (h0 : (massPair S F (0,θ)).1 = 0) :
    ⟪(F (T,θ)).2, (massPair S F (T,θ)).1⟫ = 0 := by
  let g := fun t => ⟪(F (t,θ)).2, (massPair S F (t,θ)).1⟫
  have hg (t) (ht : t ∈ Icc 0 T) : HasDerivAt g 0 t := by
    obtain ⟨hx, _, _, A, hA, ha⟩ := (hF t (hsub ht) θ).1
    obtain ⟨c,hc,_⟩ := MassChart.exists_at hs hp ho hx
    obtain ⟨hX,_,B,_,hB,_,he⟩ := c.pair_deriv hI hF (hsub ht) hc
    have hv := hF.tangent hI (hsub ht) θ
    refine (hA.inner ℝ hB).congr_deriv ?_
    rw [ha _ hX, real_inner_comm B _, (he _ hv).1, add_zero]
    exact (c.part_inner hc hv _).trans (hF.speed_angle (hsub ht) θ)
  have he := constant_of_has_deriv_right_zero (f := g)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) T (right_mem_Icc.mpr hT)
  exact he.trans (by simp [g, h0])

end RemovableSingularityLean.OneSidedCurvature
