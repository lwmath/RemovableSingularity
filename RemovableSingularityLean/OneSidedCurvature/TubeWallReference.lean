/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The reference wall as a relatively open graph

§4. Axial translation gives a nonzero differential for
the defining function. The horizontal projection recovers the base
coordinate and restricts the reference surface to any open base set.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology RemovalCriteria
open scoped RealInnerProductSpace ContDiff Manifold

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_reference {U : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {w : E3 → ℝ} {D : Set Plane} (ho : IsOpen U) (hn : ‖n‖ = 1)
    (hi : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪n,y⟫ • n))
    (hd : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪n,y⟫ • n)‖ ≤ 1)
    (hD : IsOpen D) (hu : ∀ y ∈ D, i y + w (i y) • n ∈ U) :
    let S := {x ∈ U | graphHeight n w x = 0}
    let g := fun y => i y + w (i y) • n
    embedded_surface S ∧ ∀ y ∈ D, ContDiffAt ℝ 2 (fun z => w (i z)) y ∧
      ‖fderiv ℝ (fun z => w (i z)) y‖ ≤ 1 ∧ g y ∈ S ∧ g '' D ∈ 𝓝[S] (g y) := by
  intro S g
  constructor
  · intro x hx
    have hc := (graphHeight_jet_bounds hn (hw x hx.1) (hd x hx.1) le_rfl).1
    refine ⟨graphHeight n w, hc.contMDiffAt, ?_, ?_⟩
    · intro hz
      rw [mfderiv_eq_fderiv] at hz
      have h := leaf_axial_derivative (graphHeight_translate hn w) (hc.differentiableAt (by decide))
      exact zero_ne_one ((show fderiv ℝ (graphHeight n w) x n = 0 from
        DFunLike.congr_fun hz n).symm.trans h)
    filter_upwards [ho.mem_nhds hx.1] with z hz
    exact and_iff_right hz
  intro y hy
  let P := i.toContinuousLinearMap.adjoint
  have hg : ⟪n,g y⟫ = w (i y) := by
    unfold g
    rw [inner_add_right, (hi _).mpr ⟨y, rfl⟩, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, zero_add]
  have hbase : g y - ⟪n,g y⟫ • n = i y := by rw [hg]; exact add_sub_cancel_right _ _
  have hP : P (g y) = y := i.injective ((white_projection_split hn hi (g y)).trans hbase)
  have hc := hw (g y) (hu y hy)
  have hb := hd (g y) (hu y hy)
  rw [hbase] at hc hb
  refine ⟨hc.comp y i.toContinuousLinearMap.contDiff.contDiffAt, ?_, ⟨hu y hy, ?_⟩, ?_⟩
  · have hf := (hc.differentiableAt (by decide)).hasFDerivAt
    have he : fderiv ℝ (fun z => w (i z)) y = (fderiv ℝ w (i y)).comp i.toContinuousLinearMap :=
      (hf.comp y i.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [he]
    exact ((fderiv ℝ w (i y)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) i.norm_toContinuousLinearMap_le).trans hb)
  · rw [graphHeight, hbase, hg, sub_self]
  have hp : P ⁻¹' D ∈ 𝓝 (g y) := (hD.preimage P.continuous).mem_nhds (by
    change P (g y) ∈ D
    rwa [hP])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hp] with x hx hx'
  refine ⟨P x, hx', ?_⟩
  have he : ⟪n,x⟫ = w (x - ⟪n,x⟫ • n) := sub_eq_zero.mp hx.2
  unfold g P
  rw [white_projection_split hn hi, ← he, sub_add_cancel]

end RemovableSingularityLean.OneSidedCurvature
