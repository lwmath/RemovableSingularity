/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
public import RemovableSingularityLean.Weights.BandPhi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Normalizing the cumulative update

§6. The integral is taken on the strict core.
Positivity on the larger defining region is preserved. The loss is
charged only to the mass of the preceding weight outside the core.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

@[expose] noncomputable def countPhi (S : Set E3) (W : E3 → ℝ) (k : ℝ → ℝ)
    (θ L J : ℝ) (x : E3) : ℝ :=
  bandPhi S W k θ L J x (gapBaseNormal S x x)

@[expose] noncomputable def countRaw (W Φ : E3 → ℝ) (c : ℝ) (x : E3) : ℝ :=
  W x * exp (c * Φ x)

@[expose] noncomputable def countNormalizer (R : Set E3) (W Φ : E3 → ℝ) (c : ℝ) : ℝ :=
  (∫ x in R, countRaw W Φ c x ∂radialMeasure)⁻¹

@[expose] noncomputable def countWeight (R : Set E3) (W Φ : E3 → ℝ) (c : ℝ)
    (x : E3) : ℝ :=
  countNormalizer R W Φ c * countRaw W Φ c x

theorem band_normalize {R A : Set E3} {W Φ : E3 → ℝ} {c C L e : ℝ}
    (hm : MeasurableSet R) (hsub : R ⊆ A) (hc : 0 ≤ c) (hC : 0 < C) (he : e < 1)
    (hw : ∀ x ∈ A, 0 < W x) (hi : IntegrableOn W R radialMeasure)
    (hret : 1 - e ≤ ∫ x in R, W x ∂radialMeasure)
    (hphi : AEStronglyMeasurable Φ (radialMeasure.restrict R))
    (hb : ∀ x ∈ A, -log C ≤ Φ x ∧ Φ x ≤ L) :
    let Z := countNormalizer R W Φ c
    let V := countWeight R W Φ c
    0 < Z ∧ Z ≤ C ^ c / (1-e) ∧
    IntegrableOn V R radialMeasure ∧ (∫ x in R, V x ∂radialMeasure) = 1 ∧
    ∀ x ∈ A, 0 < V x ∧ V x ≤ C ^ c / (1-e) * exp (c*L) * W x := by
  intro Z V
  have hu (x) (hx : x ∈ A) : countRaw W Φ c x ≤ W x * exp (c*L) :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hb x hx).2 hc)) (hw x hx).le
  have hr (x) (hx : x ∈ A) : 0 < countRaw W Φ c x := mul_pos (hw x hx) (exp_pos _)
  have hi' : IntegrableOn (countRaw W Φ c) R radialMeasure := by
    refine (hi.mul_const (exp (c*L))).mono'
      (hi.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable
        (hphi.const_mul c))) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg (hr x (hsub hx)).le]
    exact hu x (hsub hx)
  have hl : 1 - e ≤ (∫ x in R, countRaw W Φ c x ∂radialMeasure) * C ^ c := by
    rw [← integral_mul_const]
    refine hret.trans (setIntegral_mono_on hi (hi'.mul_const _) hm ?_)
    intro x hx
    rw [countRaw,rpow_def_of_pos hC,mul_assoc,← exp_add]
    refine le_mul_of_one_le_right (hw x (hsub hx)).le (one_le_exp_iff.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (hb x (hsub hx)).1 hc]
  have hpos := pos_of_mul_pos_left ((sub_pos.mpr he).trans_le hl) (rpow_pos_of_pos hC c).le
  have hZ : 0 < Z := inv_pos.mpr hpos
  have hZ' : Z ≤ C ^ c / (1-e) := by
    rw [le_div_iff₀ (sub_pos.mpr he)]
    exact (inv_mul_le_iff₀ hpos).mpr hl
  refine ⟨hZ,hZ',hi'.const_mul Z,?_,?_⟩
  · unfold V countWeight
    rw [integral_const_mul,countNormalizer,inv_mul_cancel₀ hpos.ne']
  intro x hx
  refine ⟨mul_pos hZ (hr x hx),?_⟩
  rw [mul_assoc,mul_comm (exp (c*L))]
  exact mul_le_mul hZ' (hu x hx) (hr x hx).le (hZ.le.trans hZ')

end RemovableSingularityLean.Weights
