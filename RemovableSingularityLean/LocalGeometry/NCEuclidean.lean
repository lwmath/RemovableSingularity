/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCHessian
import RemovableSingularityLean.RemovalCriteria.SlideDisksForm

/-!
# Comparison of genuine second derivatives in a Euclidean chart

§2. The cofactor formula gives the derivative of the
actual first derivative near zero. The Taylor comparison then
identifies the values for fields differing by a tangent field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace

open RemovalCriteria MeasureTheory
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "P" => E3 × E3
local notation "J" => E3 × (E3 →L[ℝ] E3) × E3
local notation "μ" => surfaceMeasure E3
local notation "D" => fderiv ℝ
variable {S V W : Set E3} {G : E3 → E3 → ℝ} {ν X Y : E3 → E3}
  {δ l : ℝ} {Φ Ψ : ℝ → E3 → E3} {e : ℝ → ℝ}

/-- Energy differences have actual second derivatives. This derivative
vanishes when the velocities differ by a tangent field. -/
theorem nc_euclidean
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y,z))
    (hs : embedded_surface S) (hp : proper_in S V) (hbV : B ⊆ V)
    (hstat : stationary (N := E3) G S B)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (hx : tsupport X ⊆ W) (hy : tsupport Y ⊆ W)
    {a b : ℝ → ℝ} (ha : whiteFlowEnergy (N := E3) G S W X a)
    (hb' : whiteFlowEnergy (N := E3) G S W Y b) :
    ∃ q, ncSecond (a - b) q ∧
      ((∀ x ∈ S ∩ W, ∃ f : E3 → ℝ, defines_surface_at 2 f S x ∧
        D f x ((Y - X) x) = 0) → q = 0) := by
  obtain ⟨ν,hν,_,hn⟩ := exists_measurable_unit_normal hs
  have H (Z : E3 → E3) (hZ : ContDiff ℝ 1 Z) (hz : tsupport Z ⊆ W) (c : ℝ → ℝ)
      (hc : whiteFlowEnergy (N := E3) G S W Z c) :
      ncSecond c (∫ x in S ∩ W, secondVariationDensity G Z x (ν x) ∂μ) := by
    obtain ⟨δ,Φ,hδ,h₀,hf,he⟩ := hc
    exact (window_secondVariation hl hb hh hg hs hstat hν hn ho hk hw hZ hz
      hδ h₀ hf he).2
  exact ⟨_,(H X hX hx a ha).sub (H Y hY hy b hb'),fun ht =>
    sub_eq_zero.mpr (nc_hessian hl hb hh hg hs hp hbV hstat hν hn ho hk hw hX hY hx hy ht)⟩

end RemovableSingularityLean.LocalGeometry
