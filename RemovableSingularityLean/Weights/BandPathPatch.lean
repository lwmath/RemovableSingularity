/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathOrder
public import RemovableSingularityLean.Weights.BandPatch
public import RemovableSingularityLean.Weights.BandCover
import Mathlib.Order.Filter.Finite

/-!
# Coverage of the segment in a neighborhood of each path point
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_path_patch (hp : proper_in S P₀) (h₀ : 0 < ‖x‖)
    (hn : ContDiffAt ℝ 1 n x)
    (hsg : ∀ᶠ z in 𝓝[S] x, gapBaseNormal S z z = n z ∨ gapBaseNormal S z z = -n z)
    (hseg : ∀ t : ℝ, |t| ≤ T → bandPoint x (n x) t ∈ P₀)
    {R : ℝ} (htr : bandCrosses S n R x) (hT : T ≤ R)
    (hz : 0 ∈ s) (ha : ∀ z, a 0 z = 0)
    (ho : StrictMonoOn (fun j => a j x) s)
    (hc : ∀ j ∈ s, ContDiffAt ℝ 1 (a j) x ∧
      ∀ᶠ z in 𝓝[S] x, bandPoint z (n z) (a j z) ∈ S)
    (hcov : ∀ t ∈ bandAtoms S x (n x) T, t ∈ s.image (fun j => a j x)) :
    bandPatch S T x n s a := by
  have hh : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc (-T) T, z ∈ S →
      bandPoint z (n z) t ∈ S → t ∈ s.image (fun j => a j z) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    by_cases h : bandPoint x (n x) t ∈ S
    · obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp (hcov _ ⟨abs_le.mpr ht,h⟩)
      obtain ⟨f,hf,hd⟩ := htr _ ⟨(abs_le.mpr ht).trans hT,h⟩
      obtain ⟨g,_,_,_,hu⟩ := band_implicit (p := id) contDiffAt_id hn h₀ h hf hd
      have hlim : Tendsto (fun z => (z,a j z)) (𝓝 x) (𝓝 (x,t)) := by
        rw [← hj']
        exact continuousAt_id.prodMk (hc j hj).1.continuousAt
      have hm := eventually_nhdsWithin_iff.mp (hc j hj).2
      have hfst : Tendsto (fun q : E3 × ℝ => q.1) (𝓝 (x,t)) (𝓝 x) := continuousAt_fst
      filter_upwards [hu,hfst.eventually (hlim.eventually hu),hfst.eventually hm]
        with q hq hq' hq'' hs hit
      exact Finset.mem_image.mpr ⟨j,hj,(hq' (hq'' hs)).trans (hq hit).symm⟩
    have hcl : bandPoint x (n x) t ∉ closure S :=
      fun h' => h (hp.2 ⟨h',hseg _ (abs_le.mpr ht)⟩)
    have hP : ContinuousAt (fun q : E3 × ℝ => bandPoint q.1 (n q.1) q.2) (x,t) :=
      continuousAt_fst.add ((continuousAt_snd.mul continuousAt_fst.norm).smul
        (hn.continuousAt.comp (f := Prod.fst) (x := (x,t)) continuousAt_fst))
    filter_upwards [hP.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)] with q hq _ hit
    exact (hq (subset_closure hit)).elim
  refine ⟨hn,hz,ho,fun j hj => (hc j hj).1,?_⟩
  have hm := (Finset.eventually_all s).mpr (fun j hj => (hc j hj).2)
  filter_upwards [hsg,hm,hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with y hy hy' hhy hys
  refine ⟨hy,ha _,hy',fun t => ⟨fun h => ⟨hhy _ (abs_le.mp h.1) hys h.2,h.1⟩,fun h => ⟨h.2,?_⟩⟩⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h.1
  exact hy' j hj


end RemovableSingularityLean.Weights
