/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoError
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet

/-!
# Tangential differential of the tilt vector

§4. The adjoint of the projected differential gives the
component gradients. Symmetry of the projected shape lets the same
operator estimate pass to the adjoint without changing its constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

theorem tube_iso_derivative {S U : Set E3} {x e : E3} {g w : E3 → ℝ} {M : ℝ}
    (_hs : embedded_surface S) (_hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (ho : IsOpen U) (he : ‖e‖ = 1)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hl : ∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1)
    (hm : ∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M)
    (hxU : x ∈ U) :
    let N := leafNormal (graphHeight e w)
    let n := leafNormal g x
    let A := (D (leafNormal g) x).comp (svProj n)
    let R := tubeReference e w x
    let v := fun y => svProj (N y) (leafNormal g y)
    let L := (svProj n).comp (ContinuousLinearMap.adjoint (D v x))
    let T := ((svProj n).comp (A - R)).comp (svProj n)
    let f := tubeTilt S e w x
    let d := tubeDefect S N (tubeReference e w) x
    ‖n - N x‖ ≤ 2 * f → d = tubeDistance A R 1 →
    ‖L - T‖ ≤ (6 * M + 4) * f * (1 + d) := by
  intro N n A R v L T f d hclose hdist
  obtain ⟨hc,hr,hD,_⟩ := tube_height_jet he hw hl hm hxU
  have hp : gradient (graphHeight e w) x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr.1)
  have hN : ‖N x‖ = 1 := NormedSpace.norm_normalize hp
  obtain ⟨hd,_,hformula⟩ := tube_shape_formula hc hp
  have hH : ‖D N x‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD) fun z => ?_
    calc
      ‖D N x z‖ ≤ ‖gradient (graphHeight e w) x‖ * ‖D N x z‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hr.1
      _ = ‖svProj (N x) (D (gradient (graphHeight e w)) x z)‖ := by
        rw [← hformula,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ _ := (tube_proj_le hN _).trans
        ((D (gradient (graphHeight e w)) x).le_of_opNorm_le hD z)
  have hperp : ∀ z, ⟪N x,D N x z⟫ = 0 := by
    apply tube_unit_derivative hd
    filter_upwards [ho.mem_nhds hxU] with y hy
    exact NormedSpace.norm_normalize
      (norm_pos_iff.mp (zero_lt_one.trans_le (tube_height_jet he hw hl hm hy).2.1.1))
  obtain ⟨hmc,hmu,_,_⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hmd : DifferentiableAt ℝ (leafNormal g) x := hmc.differentiableAt one_ne_zero
  have hn : ‖n‖ = 1 := hmu
  have hg' : gradient g x ≠ 0 := by
    intro hz
    simp [n,leafNormal,hz] at hn
  have hsA : ∀ a b, ⟪A a,b⟫ = ⟪a,A b⟫ :=
    tube_shape_symmetric (contMDiffAt_iff_contDiffAt.mp hg.1) hg'
  have hsR : ∀ a b, ⟪R a,b⟫ = ⟪a,R b⟫ := tube_shape_symmetric hc hp
  have hsT : ∀ a b, ⟪T a,b⟫ = ⟪a,T b⟫ := (tube_project_symmetric hn hsA hsR).2.2
  have heq : L - T = ((D v x).comp (svProj n) - T).adjoint := by
    ext1 a
    apply ext_inner_right ℝ
    intro b
    rw [ContinuousLinearMap.adjoint_inner_left,sub_apply,inner_sub_left,sub_apply,inner_sub_right,
      hsT]
    change ⟪svProj n ((D v x).adjoint a),b⟫ - _ = _
    rw [tube_proj_inner,ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [heq,LinearIsometryEquiv.norm_map]
  have hbound : ‖A - R‖ ≤ d := (tube_norm_le_distance A R).trans_eq hdist.symm
  exact tube_iso_error (A := A) (Q := D v x) hn hN hclose hH hperp hbound
    fun _ hz => tube_tilt_diff hmd hd hz

end RemovableSingularityLean.OneSidedCurvature
