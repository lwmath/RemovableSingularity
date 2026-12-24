/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular difference of a radial line integral

§5. After radial integration by parts the only
undifferentiated increments are those of the covector and the
normal. This avoids differentiating the radial normal derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Interior increment after moving the radial derivative onto the old covector. -/
@[expose] noncomputable def fluxRadialIncrement (P : Q → Cov) (N : Q → E3)
    (θ φ t : ℝ) : ℝ :=
  (P (t,φ) - P (t,θ)) (deriv (fun u => N (u,φ)) t) -
    deriv (fun u => P (u,θ)) t (N (t,φ) - N (t,θ))

/-- The polar coefficient of dP ∧ dN in the order (time, angle). -/
@[expose] noncomputable def fluxSliceWedge (P : Q → Cov) (N : Q → E3) (t θ : ℝ) : ℝ :=
  deriv (fun u => P (u,θ)) t (deriv (fun φ => N (t,φ)) θ) -
    deriv (fun φ => P (t,φ)) θ (deriv (fun u => N (u,θ)) t)

theorem flux_increment_deriv {P : Q → Cov} {N : Q → E3} {t θ : ℝ}
    (hp : DifferentiableAt ℝ (fun φ => P (t,φ)) θ)
    (hn : DifferentiableAt ℝ (fun φ => N (t,φ)) θ)
    (hc : ContinuousAt (fun φ => deriv (fun u => N (u,φ)) t) θ) :
    HasDerivAt (fun φ => fluxRadialIncrement P N θ φ t) (-fluxSliceWedge P N t θ) θ := by
  let V := fun φ => deriv (fun u => N (u,φ)) t
  let H := deriv (fun u => P (u,θ)) t
  have hEval : Continuous (fun z : Cov × E3 => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hh : Tendsto (fun φ => slope (fun r => P (t,r)) θ φ (V φ) -
      H (slope (fun r => N (t,r)) θ φ)) (𝓝[≠] θ)
      (𝓝 (deriv (fun r => P (t,r)) θ (V θ) - H (deriv (fun r => N (t,r)) θ))) :=
    (hEval.continuousAt.tendsto.comp
      ((hasDerivAt_iff_tendsto_slope.mp hp.hasDerivAt).prodMk_nhds
        (hc.tendsto.mono_left nhdsWithin_le_nhds))).sub
        (H.continuous.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hn.hasDerivAt))
  rw [hasDerivAt_iff_tendsto_slope,fluxSliceWedge,neg_sub]
  refine hh.congr' (Eventually.of_forall fun φ => ?_)
  simp only [slope_def_module,V,H,fluxRadialIncrement,sub_self,zero_apply,map_zero,sub_zero,
    smul_apply,map_smul]
  rw [smul_sub]

theorem flux_increment_bound {P : Q → Cov} {N : Q → E3} {a b c d t θ φ : ℝ} {L : ℝ≥0}
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (ht : t ∈ Ioo a b) (hθ : θ ∈ Icc c d) (hφ : φ ∈ Icc c d) :
    ‖fluxRadialIncrement P N θ φ t‖ ≤ (2 * L * L) * ‖φ - θ‖ := by
  have h := Ioo_subset_Icc_self ht
  have hi := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hp := norm_deriv_le_of_lipschitzOn hi
    (hP.comp (LipschitzWith.prodMk_right θ).lipschitzOnWith
      (fun _ hx => ⟨hx,hθ⟩ : MapsTo (fun u => (u,θ)) (Icc a b) (Icc a b ×ˢ Icc c d)))
  have hn := norm_deriv_le_of_lipschitzOn hi
    (hN.comp (LipschitzWith.prodMk_right φ).lipschitzOnWith
      (fun _ hx => ⟨hx,hφ⟩ : MapsTo (fun u => (u,φ)) (Icc a b) (Icc a b ×ˢ Icc c d)))
  have hp' := hP.dist_le_mul (t,φ) ⟨h,hφ⟩ (t,θ) ⟨h,hθ⟩
  have hn' := hN.dist_le_mul (t,φ) ⟨h,hφ⟩ (t,θ) ⟨h,hθ⟩
  simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hp' hn'
  simp only [dist_eq_norm] at hp' hn'
  simp only [mul_one,Function.comp_def] at hp hn
  refine (norm_sub_le _ _).trans ((add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hp' hn (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hp hn' (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

end RemovableSingularityLean.IntrinsicFlux
