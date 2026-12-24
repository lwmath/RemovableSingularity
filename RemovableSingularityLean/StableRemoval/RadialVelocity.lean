/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialConnection
public import RemovableSingularityLean.IntrinsicFlux.FluxRatioSpin
import RemovableSingularityLean.IntrinsicFlux.FluxFrameRemainder
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Separating the rotation of the polar frame

§7. After subtracting the tangent rotation, each derivative
of the frame is a normal vector controlled by the normal derivative.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ

/-- Position, normal and the adapted polar frame in one local chart. -/
@[expose] noncomputable def radialChartData (n : E3 → E3) (y : E3) : Data :=
  ((y,n y), fun i => radialChart n i y)

theorem radial_velocity {n : E3 → E3} {x : E3}
    (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : DifferentiableAt ℝ n x)
    (hp : svProj (n x) x ≠ 0) :
    let E := radialChart n
    let p := radialChartData n x
    DifferentiableAt ℝ (radialChartData n) x ∧ ‖fluxSpin p‖ ≤ 1 ∧
    ∀ w, ‖w‖ = 1 →
      let m := ⟪D (E 0) x w,E 1 x⟫
      ‖svProj (n x) x‖ * m = ⟪w,E 1 x⟫ - ⟪x,n x⟫ * ⟪D n x w,E 1 x⟫ ∧
      ‖D (radialChartData n) x w - m • fluxSpin p‖ ≤ 1 + ‖D n x w‖ := by
  intro E p
  obtain ⟨hE,he,hspin⟩ := radial_connection hn hd hp
  let Y := ContinuousLinearMap.pi (fun i => D (E i) x)
  let R := ((ContinuousLinearMap.id ℝ E3).prod (D n x)).prod Y
  have hY : HasFDerivAt (fun y i => E i y) Y x :=
    hasFDerivAt_pi.mpr fun i => (hE i).hasFDerivAt
  have hq : HasFDerivAt (radialChartData n) R x :=
    ((hasFDerivAt_id x).prodMk hd.hasFDerivAt).prodMk hY
  refine ⟨hq.differentiableAt,?_,?_⟩
  · have hu (i) : ‖E i x‖ = 1 := he.self_of_nhds.1.1 i
    change ‖(((0:E3),(0:E3)), (![E 1 x,-E 0 x] : Fin 2 → E3))‖ ≤ 1
    rw [Prod.norm_def,max_le_iff]
    refine ⟨by simp, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
    fin_cases i <;> simp [hu]
  intro w hw m
  refine ⟨hspin w,?_⟩
  have hx : x ∈ (Set.univ : Set E3) := mem_univ _
  have hw' : w ∈ tangentConeAt ℝ Set.univ x := by
    rw [tangentConeAt_of_mem_nhds univ_mem]; exact mem_univ w
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := Set.univ))
  have hr := flux_frame_remainder (E := E) hx hw' hn.self_of_nhds hd hE
    (he'.mono fun _ h => h.1) (he'.mono fun _ h => h.2)
  rw [hq.fderiv]
  change ‖((w,D n x w),Y w) - m • ((0,0),![E 1 x,-E 0 x])‖ ≤ _
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_zero,sub_zero,max_le_iff,hw]
  refine ⟨⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left zero_le_one⟩,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  exact (hr i).trans (le_add_of_nonneg_left zero_le_one)

end RemovableSingularityLean.StableRemoval
