/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRadialProjection
public import RemovableSingularityLean.Weights.BandFrame
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local control of the logarithm of a weight

§6. At a center, lift the weight to the tangent retraction.
Its derivative there has the true tangential gradient norm. Allow
strict slack to get one local Lipschitz bound in ambient distance.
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

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}

theorem band_log_lip (hs : embedded_surface S) (hx : x ∈ countDomain S M δ i)
    (hw : 0 < W x) (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hθ : |θ| ≤ 1) (hZ : relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B)
    {K : ℝ≥0} (hK : B + 1 < cappedRadius S (‖x‖ / 100) x * K) :
    ∃ U ∈ 𝓝 x, LipschitzOnWith K (fun z => log (W z)) (S ∩ U) := by
  have hr : 0 < ‖x‖ := hx.1.2.1
  obtain ⟨p,hpx,hc,hm,he,hd⟩ := band_retract hs hx.1.1 hr
  let f := fun z => log (W (p z))
  have hf : ContDiffAt ℝ 1 f x :=
    (hreg p x hc hm (by rwa [hpx])).log (by rw [hpx]; exact hw.ne')
  have hv := band_raise_surface hs hpx hm he hd (f := fun z => log (W z))
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hrad : ‖bandR S x‖ ≤ 1 := by
    rw [band_radial_projection hs hx.1.1 hr]
    exact (tube_proj_le (norm_gapBaseNormal hs hx.1.1) _).trans_eq (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne'])
  have ht : ‖θ • bandR S x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans hrad
  let d := relativeCurvatureRadius S x
  have hd₀ : 0 < d := div_pos (cappedRadius_pos hs (by positivity) hx.1.1) hr
  have hd₁ : d ≤ 1 := (div_le_iff₀ hr).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hr]))
  have hbound : d * ‖bandRaise x (fderiv ℝ f x)‖ ≤ B + 1 := by
    rw [hv,← sub_add_cancel (‖x‖ • _) (θ • bandR S x)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd₀.le).trans ?_
    rw [mul_add]
    exact add_le_add hZ ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans ht)
  have hl : ‖fderiv ℝ f x‖₊ < K := by
    have hh := hbound.trans_lt hK
    change d * ‖‖x‖ • (toDual ℝ E3).symm (fderiv ℝ f x)‖ < _ at hh
    rw [norm_smul,Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map,← mul_assoc,
      show d * ‖x‖ = _ from div_mul_cancel₀ (cappedRadius S (‖x‖ / 100) x) hr.ne'] at hh
    exact (mul_lt_mul_iff_right₀ (cappedRadius_pos hs (by positivity) hx.1.1)).mp hh
  obtain ⟨V,hV,hfV⟩ := hf.exists_lipschitzOnWith_of_nnNorm_lt K hl
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro u h₁ v h₂
  have hu' : p u = u := hu ⟨h₁.2.1,h₁.1⟩
  have hv' : p v = v := hu ⟨h₂.2.1,h₂.1⟩
  simpa only [f,hu',hv'] using hfV h₁.2.2 h₂.2.2

end RemovableSingularityLean.Weights
