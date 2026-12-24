/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAbsorb
public import RemovableSingularityLean.IntrinsicFlux.FluxQuarter
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

/-!
# Integrating on the geometric ray

§5. Along the actual fan the curvature on the last
quarter of every segment follows from the endpoint radius comparison.
Continuous Gauss curvature suffices for the C¹ Jacobi pair.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open MeasureTheory
open scoped NNReal ContDiff

private theorem flux_c1 {j m : ℝ → ℝ} {a b : ℝ}
    (hj : ∀ t ∈ Ioo a b, HasDerivAt j (m t) t) (hm : ContinuousOn m (Ioo a b)) :
    ContDiffOn ℝ 1 j (Ioo a b) := by
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
    ⟨fun t h => (hj t h).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact contDiffOn_zero.mpr (hm.congr (fun t h => (hj t h).deriv))

theorem flux_geometric_absorb {T H l d : ℝ} {j m f : ℝ → ℝ} {L : ℝ≥0}
    {S : Set E3} {γ V : ℝ → E3}
    (hs : embedded_surface S) (hγ : ∀ t ∈ Icc 0 T, MassUnitAt S γ V t)
    (hl : 0 < l) (hlt : l ≤ T)
    (hcomp : ∀ t ∈ Icc l T, l + t ≤ 5 / 4 * cappedRadius S d (γ t))
    (hf : LipschitzOnWith L f (Icc l T))
    (K : ℝ → ℝ) (he : ∀ t, K t = massGauss S (γ t))
    (ht : T < 2*d) (hH : 0 ≤ H) (hsmall : H * (2*d)^2 ≤ 1 / 8)
    (hj : j 0 = 0) (hm : m 0 = 1) (hK : ∀ t ∈ Ico 0 (2*d), K t ≤ H)
    (hKc : ContinuousOn K (Ico 0 (2*d)))
    (hj' : ∀ t ∈ Ico 0 (2*d), HasDerivAt j (m t) t)
    (hm' : ∀ t ∈ Ico 0 (2*d), HasDerivAt m (-K t * j t) t) :
    let u := fluxDefect j m l
    (∫ t in l..T, j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2))) ≤
      64 * (f l ^ 2 * (j l / l)) +
      ∫ t in l..T, j t * (256 * (deriv f t)^2 + (16 * |K t| + 136 * H) * (f t)^2) := by
  have hd : 0 < d := by linarith only [ht,hlt,hl]
  have hi : Icc 0 T ⊆ Ico 0 (2*d) := fun _ h => ⟨h.1,h.2.trans_lt ht⟩
  have hi' : Icc l T ⊆ Ioo 0 (2*d) := fun _ h => ⟨hl.trans_le h.1,h.2.trans_lt ht⟩
  have hsub : Ioo (0 : ℝ) (2*d) ⊆ Ico 0 (2*d) := Ioo_subset_Ico_self
  have hc : ContinuousOn j (Ioo 0 (2*d)) :=
    fun t h => (hj' t (hsub h)).continuousAt.continuousWithinAt
  have hmc : ContinuousOn m (Ioo 0 (2*d)) :=
    fun t h => (hm' t (hsub h)).continuousAt.continuousWithinAt
  have hJ := flux_c1 (j := j) (fun t h => hj' t (hsub h)) hmc
  have hM := flux_c1 (j := m) (fun t h => hm' t (hsub h)) ((hKc.mono hsub).neg.mul hc)
  have hi₀ : Icc (0 : ℝ) l ⊆ Ico 0 (2*d) := (Icc_subset_Icc_right hlt).trans hi
  have hb := flux_corrected_bounds hj hm (fun t h => hj' t (hi₀ h))
    (fun t h => hm' t (hi₀ h)) hH (fun t h => hK t (hi₀ h))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (hlt.trans ht.le) 2) hH).trans hsmall)
    hl (by linarith only [hl]) (by
      intro r hr
      rw [he]
      exact flux_last_quarter hs hd (by linarith only [hl]) (add_pos hl hl)
        (hcomp l (left_mem_Icc.mpr hlt)) (fun u hu => hγ u ⟨hu.1,hu.2.trans hlt⟩) r hr)
  have he₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.2.2.2.2.2.1 hb.1.le)
    (sq_nonneg (f l))
  refine le_trans (flux_absorb hj hm (fun t h => hj' t (hi h)) (fun t h => hm' t (hi h)) hH
    (fun t h => hK t (hi h)) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hl.trans_le hlt).le ht.le 2) hH).trans hsmall)
    hl hlt (fun _ h => hJ.contDiffAt (isOpen_Ioo.mem_nhds (hi' h)))
    (fun _ h => hM.contDiffAt (isOpen_Ioo.mem_nhds (hi' h))) (hKc.mono (hi'.trans hsub)) ?_ hf)
    (add_le_add ?_ le_rfl)
  · intro t h r hr
    rw [he]
    exact flux_last_quarter hs hd (by linarith only [hl,h.1]) (add_pos hl (hl.trans_le h.1))
      (hcomp t h) (fun u hu => hγ u ⟨hu.1,hu.2.trans h.2⟩) r hr
  apply (mul_le_mul_of_nonneg_left he₀ (by norm_num : (0 : ℝ) ≤ 16)).trans_eq
  rw [← two_mul l]
  field_simp
  ring

end RemovableSingularityLean.IntrinsicFlux
