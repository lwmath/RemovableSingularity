/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandImplicit
public import RemovableSingularityLean.Weights.BandChartNormal
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Uniqueness of the actual displacement at a transverse hit

§6. Recover the signed relative height of a second
continuous displacement by taking its normal component.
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

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_lift_equal (hp : ContDiffAt ℝ 1 p x) (hn : ContDiffAt ℝ 1 n x)
    (h0 : 0 < ‖p x‖) (ha : ContinuousAt a x)
    (hm : ∀ᶠ z in 𝓝 x, bandPoint (p z) (n z) (a z) ∈ S)
    {f : E3 → ℝ} (hf : defines_surface_at 2 f S (bandPoint (p x) (n x) (a x)))
    (hd : fderiv ℝ f (bandPoint (p x) (n x) (a x)) (n x) ≠ 0)
    {B : E3 → E3} (hc : ContinuousAt B x) (he : B x = (a x * ‖p x‖) • n x)
    (hu : ∀ᶠ z in 𝓝 x, ‖n z‖ = 1)
    (hb : ∀ᶠ z in 𝓝 x, p z + B z ∈ S ∧ ∃ c : ℝ, B z = c • n z) :
    ∀ᶠ z in 𝓝 x, (a z * ‖p z‖) • n z = B z := by
  obtain ⟨_,_,_,_,huniq⟩ := band_implicit hp hn h0 hm.self_of_nhds hf hd
  let d := fun z => ⟪n z,B z⟫ / ‖p z‖
  have hc' : ContinuousAt d x :=
    (hn.continuousAt.inner hc).div hp.continuousAt.norm h0.ne'
  have he' : d x = a x := by
    dsimp only [d]
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,hu.self_of_nhds,one_pow,mul_one,
      mul_div_cancel_right₀ _ h0.ne']
  have ht : Tendsto (fun z => (z,d z)) (𝓝 x) (𝓝 (x,a x)) := by
    rw [← he']
    exact continuousAt_id.prodMk hc'
  have ht' : Tendsto (fun z => (z,a z)) (𝓝 x) (𝓝 (x,a x)) :=
    continuousAt_id.prodMk ha
  filter_upwards [ht.eventually huniq,ht'.eventually huniq,hm,hu,hb,
    hp.continuousAt.norm.eventually (lt_mem_nhds h0)] with z hz hz' hmem hv hB hr
  obtain ⟨hs,c,hc⟩ := hB
  have hdz : (d z * ‖p z‖) • n z = B z := by
    dsimp only [d]
    rw [div_mul_cancel₀ _ hr.ne',hc,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,
      one_pow,mul_one]
  have hhit : bandPoint (p z) (n z) (d z) ∈ S := by rwa [bandPoint,hdz]
  have heq : a z = d z := (hz' hmem).trans (hz hhit).symm
  rwa [heq]

end RemovableSingularityLean.Weights
