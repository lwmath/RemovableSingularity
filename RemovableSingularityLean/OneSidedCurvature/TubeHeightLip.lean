/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import RemovableSingularityLean.LocalGeometry.SVApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Lipschitz tests for the height divergence identity

§4. On a relatively compact oriented window the area
is finite. The convergent smooth jets are uniformly bounded. Cutting
off their ambient representatives preserves the entire relative jet.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_height_lip {d u : E3 → ℝ} {Y : E3 → E3} {C : ℝ}
    (hs : embedded_surface S) (ho : IsOpen W)
    (hm : MeasurableSet (S ∩ W)) (hf : μ (S ∩ W) < ⊤)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ x ∈ S ∩ W, euclideanUnitNormal S x (N x))
    (hb : ∀ x ∈ S ∩ W, |d x| ≤ C ∧ ‖Y x‖ ≤ C)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ W →
      let J := fun x => φ x * d x + ⟪Y x,gapBaseGradient S φ x⟫
      IntegrableOn J (S ∩ W) μ ∧ (∫ x in S ∩ W, J x ∂μ) = 0)
    (hk : HasCompactSupport ((S ∩ W).domRestrict u)) (hl : ∃ K, LipschitzOnWith K u (S ∩ W)) :
    let J := fun x => u x * d x + ⟪Y x,gapBaseGradient S u x⟫
    IntegrableOn J (S ∩ W) μ ∧ (∫ x in S ∩ W, J x ∂μ) = 0 := by
  intro J
  let M := S ∩ W
  obtain ⟨v,_,k,L,hk',hks,hv,hlim⟩ :=
    sv_approx hm ho inter_subset_right (sv_cover hs ho hN hn) hk hl
  obtain ⟨χ,_,hc,_,ht,_,h₁,_⟩ := mass_cutoff hk' ho (hks.trans inter_subset_right)
  let F' := fun n x => v n x * d x + ⟪Y x,gapBaseGradient S (v n) x⟫
  have he (n) : IntegrableOn (F' n) M μ ∧ (∫ x in M, F' n x ∂μ) = 0 := by
    obtain ⟨hi,hz⟩ := h (χ * v n) (hc.mul (hv n).1) (tsupport_mul_subset_left.trans ht)
    have hχ : EqOn (χ * v n) (v n) M := by
      intro x hx
      rw [Pi.mul_apply]
      by_cases h₀ : v n x = 0
      · rw [h₀,mul_zero]
      rw [h₁ x ((hv n).2.2.2.2.1 x hx h₀),one_mul]
    have heq : EqOn (fun x => (χ * v n) x * d x + ⟪Y x,gapBaseGradient S (χ * v n) x⟫)
        (F' n) M := by
      intro x hx
      have hh : χ * v n =ᶠ[𝓝[S] x] v n := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2)]
          with z hz hz' using hχ ⟨hz,hz'⟩
      simp only [F',hχ hx,gapBaseGradient,gapTangentialGradient,gradientWithin,
        hh.fderivWithin_eq_of_mem hx.1]
    exact ⟨hi.congr_fun heq hm,(setIntegral_congr_fun hm heq.symm).trans hz⟩
  have hmeas (n) : AEStronglyMeasurable (F' n) ((μ).restrict M) := (he n).1.aestronglyMeasurable
  have hdom (n) : ∀ᵐ x ∂(μ).restrict M, ‖F' n x‖ ≤ L * C + C * L := by
    filter_upwards [ae_restrict_mem hm] with x hx
    have hjet := (hv n).2.2.2.2.2 x hx
    rw [← higher_lip_jet hs ho hx (hn x hx),Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hjet
    obtain ⟨hd,hY⟩ := hb x hx
    have hC := (norm_nonneg _).trans hY
    have hL := (abs_nonneg _).trans hjet.1
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hjet.1 hd (abs_nonneg _) hL
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hY hjet.2 (norm_nonneg _) hC)
  have hconv : ∀ᵐ x ∂(μ).restrict M, Tendsto (fun n => F' n x) atTop (𝓝 (J x)) := by
    filter_upwards [ae_restrict_mem hm,hlim] with x hx hh
    simp only [← higher_lip_jet hs ho hx (hn x hx)] at hh
    exact (hh.fst_nhds.mul_const _).add (tendsto_const_nhds.inner hh.snd_nhds)
  have hi := integrableOn_const (C := L * C + C * L) hf.ne
  have hi' : IntegrableOn J M μ := by
    refine Integrable.mono' hi (aestronglyMeasurable_of_tendsto_ae atTop hmeas hconv) ?_
    filter_upwards [hconv,ae_all_iff.mpr hdom] with x hx hx'
    exact le_of_tendsto' hx.norm hx'
  exact ⟨hi',
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ hmeas hi hdom hconv)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).2.symm))⟩

end RemovableSingularityLean.OneSidedCurvature
