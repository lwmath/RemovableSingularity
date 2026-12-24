/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassWeightedWindow
public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
import RemovableSingularityLean.OneSidedCurvature.MassAnnulusCutoff
import RemovableSingularityLean.OneSidedCurvature.MassAnnulusEnergy
import RemovableSingularityLean.OneSidedCurvature.MassAnnulusWindow
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform tail for the relative curvature radius

§4 and §6. Apply the mass estimate at physical
threshold 2 R t. The factor R^q cancels the cost of the ambient cutoff.
Only the area of the enlarged annulus remains.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

theorem mass_annulus_tail {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {q D : ℝ} (hq : 2 < q) (hD : 0 < D) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {S U : Set E3} {R : ℝ},
    let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R}
    let W := {x : E3 | R/4 < ‖x‖ ∧ ‖x‖ < 4*R}
    embedded_surface S → proper_in S U → IsOpen U → massStationary F S →
    0 < R → R ≤ ρ → W ⊆ U →
    (∀ u : E3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∀ x, 0 ≤ u x) → (∫⁻ x in S ∩ U, E ((1 + gapBaseCurvature S x) ^ q * u x ^ q) ∂μ) ≤
        E D * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ)) →
    ∀ t ∈ Ioc (0:ℝ) (1/200), μ {x ∈ S ∩ V | relativeCurvatureRadius S x < t} ≤
      E (C * t ^ q) * μ (S ∩ W) := by
  obtain ⟨A,τ,hA,hτ,htail⟩ := mass_weighted_window hl hb hh hf hell hq
  obtain ⟨L,hL,hcut⟩ := mass_annulus_cutoff
  have hq' : 0 < q := by linarith
  refine ⟨A * 2^q * D * (L^q + 1),min (1/16) τ,by positivity,by positivity,?_⟩
  intro S U R V W hs hp ho hstat hr hr' hsub hhi t ht
  let K := {x : E3 | R/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3*R}
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  obtain ⟨hk,hw,_,hkw,hwin⟩ := mass_annulus_window hr hr₁
  have hku : K ⊆ U := hkw.trans (inter_subset_left.trans hsub)
  obtain ⟨w,hc,hsupp,hts,hval,hone,hder⟩ := hcut _ hr
  have henergy := mass_annulus_energy (U := U) hs hw hr (by linarith) hL hq' hc hts hval hder
  have hmass : (∫⁻ y in S ∩ K, massEnergy S q (fun _ => 1) y ∂μ) ≤
      E D * (E ((L^q + 1) / R^q) * μ (S ∩ W)) := by
    refine le_trans ?_ ((hhi w hc hsupp (hts.trans hsub) (fun x => (hval x).1)).trans
      (mul_le_mul_right henergy _))
    refine le_trans ?_ (lintegral_mono_set (inter_subset_inter_right S hku))
    apply setLIntegral_mono' (hp.isCompact_inter hk hku).measurableSet
    intro x hx
    have hg : gapBaseGradient S (fun _ => 1) x = 0 := by
      simp [gapBaseGradient,gapTangentialGradient,gradientWithin]
    simp only [massEnergy,hg,norm_zero,Real.zero_rpow hq'.ne',abs_one,Real.one_rpow,
      mul_one,add_zero,hone x hx.2]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (RemovalCriteria.gapBaseCurvature_nonneg S x)
      (le_add_of_nonneg_left zero_le_one) hq'.le)
  have ht' : 0 < t := ht.1
  have hsml : 2*R*t ≤ R/100 := by linarith only [mul_le_mul_of_nonneg_left ht.2 hr.le]
  have h := htail (V := V) hs hstat hp ho hk (subset_inter hku (hkw.trans inter_subset_right))
    (fun x hx => hwin t ht x hx.2) (by positivity) hsml (by linarith only [hsml,hr,hr₂])
    (fun _ => 1) (fun _ _ => contDiffWithinAt_const)
  rw [setLIntegral_const,abs_one,Real.one_rpow,ENNReal.ofReal_one,one_mul] at h
  refine ((measure_mono (mass_annulus_radius hr ht')).trans
    (h.trans (mul_le_mul_right hmass _))).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by positivity) ht'.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  congr 2
  field_simp

end RemovableSingularityLean.OneSidedCurvature
