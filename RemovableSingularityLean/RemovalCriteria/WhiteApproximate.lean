/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteSecondTest
public import RemovableSingularityLean.RemovalCriteria.SlideDisksStability

/-!
# Approximation of Euclidean second variation tests

§1 and §3. Keep the energy window fixed while cutting the field
off near the puncture. Both flows realize the corresponding quadratic
forms using the same measurable choice of unit normal.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory
open scoped Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1

/-- On a stationary embedded surface the field can be made zero near the
origin with arbitrarily small increase in the second variation of energy. -/
theorem white_approximate {S : Set E} {G : E → E → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S B) (h₀ : (0 : E) ∈ S) :
    whiteApproximation (N := E) G S B 0 := by
  obtain ⟨ν, hν, _, hn⟩ := exists_measurable_unit_normal hs
  intro P hP W ho hk hw hsub D hD ε hε
  let Y : E → E := P
  have hY : ContDiff ℝ 1 Y := contMDiff_vectorSpace_iff_contDiff.mp hP
  have htest (X : E → E) (hX : ContDiff ℝ 1 X) (hx : tsupport X ⊆ W) :
      whiteSecondTest (N := E) G S W X
        (∫ x in S ∩ W, secondVariationDensity G X x (ν x) ∂(surfaceMeasure E)) := by
    obtain ⟨δ, Φ, e, hδ, hid, hf, he, _⟩ := hstat X
      (contMDiff_vectorSpace_iff_contDiff.mpr hX) W ho hk hw hx
    obtain ⟨_, d, hd, hd'⟩ := window_secondVariation hl hb hh hg hs hstat hν hn ho hk hw
      hX hx hδ hid hf he
    exact ⟨δ, Φ, e, d, hδ, hid, hf, he, hd, hd'⟩
  obtain ⟨f, hf, h₁, hf₀, hlt⟩ := white_cutoff_variation hl hb hh hg hs hstat hν hn h₀
    ho hk hw hY hsub hD hε
  let Z := (1 - f) • Y
  have hZ : ContDiff ℝ 1 Z := (contDiff_const.sub hf).smul hY
  have hz : tsupport Z ⊆ W := (tsupport_smul_subset_right (1 - f) Y).trans hsub
  refine ⟨Z, _, _, contMDiff_vectorSpace_iff_contDiff.mpr hZ, hz, ?_, ?_,
    htest Y hY hsub, htest Z hZ hz, hlt⟩
  · filter_upwards [h₁] with x hx
    change (1 - f) x • Y x = 0
    simp only [Pi.sub_apply, hx, sub_self, zero_smul]
  · intro x hx
    change (1 - f) x • Y x = Y x
    simp only [Pi.sub_apply, (hf₀ x hx).eq_of_nhds, Pi.zero_apply, Pi.one_apply, sub_zero, one_smul]

end RemovableSingularityLean.RemovalCriteria
