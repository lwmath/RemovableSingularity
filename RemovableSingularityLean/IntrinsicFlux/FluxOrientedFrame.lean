/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Oriented parallel frame along a curve of normals

§5. The positive quarter turn of a tangent direction is
the cross product with the unit normal. When the direction has normal
derivative, its quarter turn also has normal derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Filter Topology OneSidedCurvature
open scoped RealInnerProductSpace

/-- The oriented tangent frame with prescribed first vector. -/
@[expose] noncomputable def fluxOrientedFrame (n e : E3) : Fin 2 → E3 := ![e, tubeCross n e]

theorem flux_oriented_frame {n e : E3} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (ho : ⟪n,e⟫ = 0) :
    Orthonormal ℝ (fluxOrientedFrame n e) ∧ ∀ i, ⟪n,fluxOrientedFrame n e i⟫ = 0 := by
  have hv : ‖tubeCross n e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [tubeCross_norm_sq, hn, he, ho]
  have hvn : ⟪tubeCross n e,n⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
  have hve : ⟪tubeCross n e,e⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
  have hev := (real_inner_comm (tubeCross n e) e).trans hve
  have hnv := (real_inner_comm (tubeCross n e) n).trans hvn
  constructor
  · refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [fluxOrientedFrame, he, hv, hve, hev]
  intro i
  fin_cases i <;> simp [fluxOrientedFrame, ho, hnv]

theorem flux_oriented_parallel {N V : ℝ → E3} {t : ℝ} {w : E3} {c : ℝ}
    (hn : ∀ᶠ u in 𝓝 t, ‖N u‖ = 1) (ho : ⟪N t,V t⟫ = 0)
    (hN : HasDerivAt N w t) (hV : HasDerivAt V (c • N t) t) :
    ∀ i, ∃ d : ℝ, HasDerivAt (fun u => fluxOrientedFrame (N u) (V u) i) (d • N t) t := by
  intro i
  fin_cases i
  · exact ⟨c, hV⟩
  have hw : ⟪N t,w⟫ = 0 := by
    have h := (hN.inner ℝ hN).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (hn.mono fun u hu => by
        dsimp only
        rw [real_inner_self_eq_norm_sq, hu, one_pow]))
    rw [real_inner_comm (N t) w] at h
    linarith only [h]
  have hz : tubeCross (N t) (tubeCross w (V t)) = 0 := by
    rw [tubeCross_cross, ho, hw, zero_smul, zero_smul, sub_self]
  have hh := tubeCross_cross (N t) (N t) (tubeCross w (V t))
  rw [hz, ← tubeCrossL_apply, map_zero, real_inner_self_eq_norm_sq, hn.self_of_nhds,
    one_pow, one_smul] at hh
  refine ⟨⟪N t,tubeCross w (V t)⟫, ?_⟩
  rw [sub_eq_zero.mp hh.symm]
  have hp := tubeCrossL.hasFDerivAt.comp_hasDerivAt (l := tubeCrossL) t hN
  have hd := hp.clm_apply hV
  have hc : tubeCrossL (N t) (N t) = 0 := by simp [tubeCrossL_apply, tubeCross]
  simpa only [Function.comp_apply, map_smul, hc, smul_zero, add_zero] using! hd

end RemovableSingularityLean.IntrinsicFlux
