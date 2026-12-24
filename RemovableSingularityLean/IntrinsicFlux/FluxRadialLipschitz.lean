/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialChange
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Lipschitz primitive up to a moving radial endpoint

§5. At fixed radius, integration by parts controls the
angular change without a mixed second derivative. The remaining
integral is bounded by the displacement of the endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter MeasureTheory
open scoped NNReal

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

variable {P : Q → Cov} {N : Q → E3} {a b c d : ℝ} {L : ℝ≥0}

private theorem flux_lip_slice {E : Type*} [PseudoEMetricSpace E] {F : Q → E} {θ : ℝ}
    (hF : LipschitzOnWith L F (Icc a b ×ˢ Icc c d)) (hθ : θ ∈ Icc c d) :
    LipschitzOnWith L (fun t => F (t,θ)) (Icc a b) := by
  simpa only [mul_one,Function.comp_def] using hF.comp
    (LipschitzWith.prodMk_right θ).lipschitzOnWith
    (fun _ hx => ⟨hx,hθ⟩ : MapsTo (fun u => (u,θ)) (Icc a b) (Icc a b ×ˢ Icc c d))

private theorem flux_radial_fixed_bound {θ φ r M : ℝ}
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (hc : ∀ ψ ∈ Icc c d, ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (fun u => N (u,ψ)) t)
    (hM : ∀ z ∈ Icc a b ×ˢ Icc c d, ‖P z‖ ≤ M)
    (hr : r ∈ Icc a b) (hθ : θ ∈ Icc c d) (hφ : φ ∈ Icc c d) :
    ‖(∫ t in a..r, fluxRadialForm P N (t,φ)) - (∫ t in a..r, fluxRadialForm P N (t,θ))‖ ≤
      (2 * L * L * (b - a) + 2 * M * L) * ‖φ - θ‖ := by
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
  have he := (flux_radial_change (P := P) (N := N) (θ := θ) (φ := φ) hr.1
    ((flux_lip_slice hP hθ).mono hsub) ((flux_lip_slice hP hφ).mono hsub)
    (fun t ht => hc _ hθ t (hsub ht)) (fun t ht => hc _ hφ t (hsub ht))).2
  have hi : ‖∫ t in a..r, fluxRadialIncrement P N θ φ t‖ ≤
      (2 * L * L * ‖φ - θ‖) * (b - a) := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (C := 2 * L * L * ‖φ - θ‖) ?_) ?_
    · have ha : ∀ᵐ t : ℝ, t ∈ Icc a b → t ∈ Ioo a b := by
        filter_upwards [Ioo_ae_eq_Icc (a := a) (b := b)] with t h
        exact h.mpr
      filter_upwards [ha] with t ht hu
      rw [uIoc_of_le hr.1] at hu
      exact flux_increment_bound hP hN (ht (hsub (Ioc_subset_Icc_self hu))) hθ hφ
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub hr.2 le_rfl) (by positivity)
  have hb (t) (ht : t ∈ Icc a b) :
      ‖P (t,θ) (N (t,φ) - N (t,θ))‖ ≤ M * (L * ‖φ - θ‖) := by
    have hn := hN.dist_le_mul (t,φ) ⟨ht,hφ⟩ (t,θ) ⟨ht,hθ⟩
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hn
    simp only [dist_eq_norm] at hn
    have hpt := hM (t,θ) ⟨ht,hθ⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hpt hn (norm_nonneg _) ((norm_nonneg _).trans hpt))
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hi ((norm_sub_le _ _).trans
    (add_le_add (hb r hr) (hb a ⟨le_rfl,hr.1.trans hr.2⟩)))).trans_eq ?_)
  ring

theorem flux_radial_lipschitz {T : ℝ → ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (hc : ∀ z ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 1 N z)
    (hT : LipschitzOnWith K T (Icc c d)) (hm : MapsTo T (Icc c d) (Icc a b)) :
    ∃ J, LipschitzOnWith J (fun θ => ∫ t in a..T θ, fluxRadialForm P N (t,θ)) (Icc c d) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hP.continuousOn
  let M := max B 0
  have hM : ∀ z ∈ Icc a b ×ˢ Icc c d, ‖P z‖ ≤ M := fun z hz => (hB z hz).trans (le_max_left _ _)
  have hM₀ : 0 ≤ M := le_max_right _ _
  have hd (ψ) (hψ : ψ ∈ Icc c d) (t) (ht : t ∈ Icc a b) :
      ContDiffAt ℝ 1 (fun u => N (u,ψ)) t := by
    have hp : ContDiffAt ℝ 1 (fun u => (u,ψ)) t := contDiffAt_id.prodMk contDiffAt_const
    exact (hc _ ⟨ht,hψ⟩).comp t hp
  have hba := sub_nonneg.mpr hab
  refine ⟨⟨M * L * K + (2 * L * L * (b - a) + 2 * M * L),by positivity⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro φ hφ θ hθ
  have hi (r) (hr : r ∈ Icc a b) :
      IntervalIntegrable (fun t => fluxRadialForm P N (t,φ)) volume a r :=
    (flux_radial_parts_integrable hr.1 ((flux_lip_slice hP hφ).mono (Icc_subset_Icc_right hr.2))
      (fun t ht => hd _ hφ t (Icc_subset_Icc_right hr.2 ht))).1
  have htail : ‖∫ t in T θ..T φ, fluxRadialForm P N (t,φ)‖ ≤ M * L * |T φ - T θ| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    have ha : ∀ᵐ t : ℝ, t ∈ Icc a b → t ∈ Ioo a b := by
      filter_upwards [Ioo_ae_eq_Icc (a := a) (b := b)] with t h
      exact h.mpr
    filter_upwards [ha] with t ht hu
    have ht' := uIcc_subset_Icc (hm hθ) (hm hφ) (uIoc_subset_uIcc hu)
    have h := ht ht'
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hM _ ⟨ht',hφ⟩)
        (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds h.1 h.2) (flux_lip_slice hN hφ))
        (norm_nonneg _) hM₀)
  have hl := hT.dist_le_mul φ hφ θ hθ
  rw [Real.dist_eq,dist_eq_norm] at hl
  refine (dist_triangle _ (∫ t in a..T θ, fluxRadialForm P N (t,φ)) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,
    intervalIntegral.integral_interval_sub_left (hi _ (hm hφ)) (hi _ (hm hθ))]
  refine (add_le_add (htail.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    (flux_radial_fixed_bound hP hN hd hM (hm hθ) hθ hφ)).trans_eq ?_
  change _ = (M * L * K + (2 * L * L * (b - a) + 2 * M * L)) * ‖φ - θ‖
  ring

end RemovableSingularityLean.IntrinsicFlux
