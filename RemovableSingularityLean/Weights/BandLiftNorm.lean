/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLiftEqual
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Physical height on either side of the counting line

§6. The chart and the wall may use opposite normals.
Take norms only after identifying the displacement vector.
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

theorem band_lift_norm (hp : ContDiffAt ℝ 1 p x) (hn : ContDiffAt ℝ 1 n x)
    (h0 : 0 < ‖p x‖) (ha : ContinuousAt a x)
    (hm : ∀ᶠ z in 𝓝 x, bandPoint (p z) (n z) (a z) ∈ S)
    {f : E3 → ℝ} (hf : defines_surface_at 2 f S (bandPoint (p x) (n x) (a x)))
    (hd : fderiv ℝ f (bandPoint (p x) (n x) (a x)) (n x) ≠ 0)
    (hs : embedded_surface S) (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (hsign : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    {N : E3 → E3} {d : E3 → ℝ} (hc : ContinuousAt N x) (hdc : ContinuousAt d x)
    (he : d x • N x = (a x * ‖p x‖) • n x)
    (hl : ∀ᶠ z in 𝓝 x, 0 < d z ∧
      (N z = gapBaseNormal S (p z) (p z) ∨ N z = -gapBaseNormal S (p z) (p z)) ∧
      p z + d z • N z ∈ S) :
    ∀ᶠ z in 𝓝 x, |a z| * ‖p z‖ = d z := by
  have hu : ∀ᶠ z in 𝓝 x, ‖n z‖ = 1 := by
    filter_upwards [hmem,hsign] with z hz hz'
    have h := norm_gapBaseNormal hs hz
    rcases hz' with h'|h' <;> simpa only [h',norm_neg] using h
  have hv := band_lift_equal hp hn h0 ha hm hf hd (B := fun z => d z • N z) (hdc.smul hc) he hu (by
    filter_upwards [hl,hsign] with z h h'
    refine ⟨h.2.2,?_⟩
    rcases h.2.1 with hN|hN <;> rcases h' with heq|heq <;>
      simp only [hN,heq,neg_neg,smul_neg,← neg_smul] <;> exact ⟨_,rfl⟩)
  filter_upwards [hv,hl,hu,hmem] with z h hz hn' hz'
  change (a z * ‖p z‖) • n z = d z • N z at h
  have hu' : ‖N z‖ = 1 := by
    rcases hz.2.1 with hN|hN <;> simp only [hN,norm_neg,norm_gapBaseNormal hs hz']
  simpa only [norm_smul,Real.norm_eq_abs,abs_mul,abs_norm,hn',hu',mul_one,abs_of_pos hz.1]
    using congrArg norm h

end RemovableSingularityLean.Weights
