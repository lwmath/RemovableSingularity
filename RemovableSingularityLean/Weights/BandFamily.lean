/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCover
public import RemovableSingularityLean.Weights.BandImplicit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Choose

/-!
# The finite family of moving hits

§6. Label each continuation by its original signed
height. Local uniqueness forces the central label to remain
zero. Coverage includes both endpoints of the closed segment.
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p n : X → E3} {z : X} {S : Set E3} {T : ℝ}

theorem band_family (hp : ContDiffAt ℝ 1 p z) (hn : ContDiffAt ℝ 1 n z)
    (hmem : ∀ᶠ w in 𝓝 z, p w ∈ S) (h0 : 0 < ‖p z‖) (hprop : proper_in S P₀)
    (hseg : ∀ t : ℝ, |t| ≤ T → bandPoint (p z) (n z) t ∈ P₀)
    {s : Finset ℝ} (hs : ∀ t, t ∈ s ↔ t ∈ bandAtoms S (p z) (n z) T)
    (hi : 0 ∈ s) (htr : ∀ t ∈ bandAtoms S (p z) (n z) T,
      ∃ f, defines_surface_at 2 f S (bandPoint (p z) (n z) t) ∧
        fderiv ℝ f (bandPoint (p z) (n z) t) (n z) ≠ 0) :
    ∃ a : ℝ → X → ℝ, (∀ y ∈ s, a y z = y) ∧ (∀ᶠ w in 𝓝 z, a 0 w = 0) ∧
      (∀ y ∈ s, ContDiffAt ℝ 1 (a y) z ∧
        ContDiffAt ℝ 1 (fun w => bandPoint (p w) (n w) (a y w)) z ∧
        ∀ᶠ w in 𝓝 z, bandPoint (p w) (n w) (a y w) ∈ S) ∧
      ∀ᶠ w in 𝓝 z, ∀ t, t ∈ bandAtoms S (p w) (n w) T ↔
        t ∈ s.image (fun y => a y w) ∧ |t| ≤ T := by
  have he (y) (hy : y ∈ s) : ∃ a : X → ℝ, a z = y ∧ ContDiffAt ℝ 1 a z ∧
      (∀ᶠ w in 𝓝 z, bandPoint (p w) (n w) (a w) ∈ S) ∧
      (∀ᶠ q : X × ℝ in 𝓝 (z,y), bandPoint (p q.1) (n q.1) q.2 ∈ S → q.2 = a q.1) := by
    have h := (hs y).mp hy
    obtain ⟨f,hf,hd⟩ := htr y h
    exact band_implicit hp hn h0 h.2 hf hd
  choose! a ha hc hm hu using he
  refine ⟨a,ha,?_,?_,band_cover hp.continuousAt hn.continuousAt hprop hseg hs hm hu⟩
  · have hh : Tendsto (fun w => (w,(0:ℝ))) (𝓝 z) (𝓝 (z,0)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hh.eventually (hu 0 hi),hmem] with w hw hw'
    exact (hw (by simpa only [bandPoint,zero_mul,zero_smul,add_zero] using hw')).symm
  intro y hy
  exact ⟨hc y hy,hp.add (((hc y hy).mul (hp.norm ℝ (norm_pos_iff.mp h0))).smul hn),hm y hy⟩

end RemovableSingularityLean.Weights
