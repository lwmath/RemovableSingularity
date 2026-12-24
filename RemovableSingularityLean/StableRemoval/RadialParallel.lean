/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialVelocity
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Parallel variation of the polar frame

§7. Along a radial step subtract the infinitesimal
in-plane rotation. Both frame velocities then lie on the normal line,
as required by the variation identity for the anisotropic coefficient.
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
local notation "Cov" => E3 →L[ℝ] ℝ

theorem radial_parallel_path {n : E3 → E3} {x : E3}
    (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : DifferentiableAt ℝ n x) (hp : svProj (n x) x ≠ 0) :
    let E := radialChart n
    let p := radialChartData n x
    let w := E 0 x
    let m := ⟪D (E 0) x w,E 1 x⟫
    ∃ (X : ℝ → E3) (Y : ℝ → Fin 2 → E3), X 0 = x ∧ Y 0 = p.2 ∧ HasDerivAt X w 0 ∧
      (∀ i, ∃ c : ℝ, HasDerivAt (fun t => Y t i) (c • n x) 0) ∧
      ∀ φ : Data → ℝ, DifferentiableAt ℝ φ p →
        HasDerivAt (fun t => φ ((X t,n (X t)),Y t))
          (D (φ ∘ radialChartData n) x w - m * D φ p (fluxSpin p)) 0 := by
  intro E p w m
  let X := fun t : ℝ => x + t • w
  let V := fun t => radialChartData n (X t) - t • (m • fluxSpin p)
  let Y := fun t => (V t).2
  have hx : X 0 = x := by simp [X]
  have hX : HasDerivAt X w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have hv : V 0 = p := by simp [V,hx,p]
  obtain ⟨hE,he,_⟩ := radial_connection hn hd hp
  obtain ⟨ho,hu⟩ := he.self_of_nhds
  refine ⟨X,Y,hx,congrArg Prod.snd hv,hX,?_,?_⟩
  · intro i
    have hsk (j k) : ⟪E j x,D (E k) x w⟫ = -⟪D (E j) x w,E k x⟫ := by
      have hh : (fun y => ⟪E j y,E k y⟫) =ᶠ[𝓝 x] Function.const E3 (if j = k then 1 else 0) :=
        he.mono fun _ hy => orthonormal_iff_ite.mp hy.1 j k
      have h := fderiv_inner_apply ℝ (hE j) (hE k) w
      rw [hh.fderiv_eq,fderiv_const] at h
      change (0:ℝ) = _ at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hz (j) : ⟪E j x,D (E j) x w⟫ = 0 := by
      have h := hsk j j
      rw [real_inner_comm (E j x) _] at h
      linarith only [h]
    have hvel : D (E i) x w - m • ![E 1 x,-E 0 x] i = ⟪n x,D (E i) x w⟫ • n x := by
      have h := jo_dual_expand hn.self_of_nhds hu hu (orthonormal_iff_ite.mp ho) (D (E i) x w)
      rw [Fin.sum_univ_two] at h
      have h₀ : m • ![E 1 x,-E 0 x] i =
          ⟪E 0 x,D (E i) x w⟫ • E 0 x + ⟪E 1 x,D (E i) x w⟫ • E 1 x := by
        fin_cases i
        · simp [hz,m,real_inner_comm (D (E 0) x w) (E 1 x)]
        simp [hsk 0 1,hz,m]
      rw [h₀,h,sub_sub_cancel]
    refine ⟨⟪n x,D (E i) x w⟫,?_⟩
    rw [← hvel]
    have h := (hE i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hX hx.symm
    have h' : HasDerivAt (fun t : ℝ => t • (m • ![E 1 x,-E 0 x] i))
        (m • ![E 1 x,-E 0 x] i) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (m • ![E 1 x,-E 0 x] i)
    exact h.sub h'
  intro φ hφ
  have hq := (radial_velocity hn hd hp).1
  have h := hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hX hx.symm
  have h' : HasDerivAt (fun t : ℝ => t • (m • fluxSpin p)) (m • fluxSpin p) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (m • fluxSpin p)
  have hV : HasDerivAt V (D (radialChartData n) x w - m • fluxSpin p) 0 := h.sub h'
  have hu' := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hV hv.symm
  rw [map_sub,map_smul,smul_eq_mul] at hu'
  rw [fderiv_comp (f := radialChartData n) x hφ hq,ContinuousLinearMap.comp_apply]
  refine hu'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change φ ((X t,n (X t)),Y t) = φ (V t)
  have hfst : (V t).1 = (X t,n (X t)) := by
    change (X t,n (X t)) - t • (m • ((0,0) : E3 × E3)) = _
    rw [show ((0,0) : E3 × E3) = 0 from rfl,smul_zero,smul_zero,sub_zero]
  rw [← hfst]

end RemovableSingularityLean.StableRemoval
