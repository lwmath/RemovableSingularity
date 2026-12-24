/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRec
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic differentials of the mass and the relative height

The fixed list may contain sheets beyond the end of the current
counting segment.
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

theorem band_patch_mass_deriv (hs : embedded_surface S)
    (hf : bandPathFrame S M δ i x p n s a)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    {j : ℝ} (hj : j ∈ s) :
    let f := fun z => log (bandMass W z (n z) (a j z))
    let g := bandHit p (n ∘ p) (fun b => a b ∘ p) j
    HasFDerivAt (fun z => f (p z)) (bandHitForm S W g x) x := by
  intro f g
  obtain ⟨hx,⟨hn,_,_,ha,hv⟩,hu,hpx,hpc,hm,_,_⟩ := hf
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hm⟩
  have h₁ := (show ContDiffAt ℝ 1 (a j) (p x) by rw [hpx]; exact ha _ hj).comp x hpc
  have h₂ := (show ContDiffAt ℝ 1 n (p x) by rwa [hpx]).comp x hpc
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hc : ContDiffAt ℝ 1 g x :=
    hpc.add ((h₁.mul (hpc.norm ℝ (norm_pos_iff.mp hr))).smul h₂)
  have hg : ∀ᶠ z in 𝓝 x, g z ∈ S := (ht.eventually hv).mono fun _ h => h.2.2.1 _ hj
  have hd : g x ∈ countDomain S M δ i := by
    simpa only [g,bandHit,Function.comp_apply,hpx] using hu j hj
  have hW := band_regular_within hs hd.1.1 hd.1.2.1 hreg hd
  have H := band_pullback (p := g) (f := fun z => log (W z)) hs
    (hc.differentiableAt one_ne_zero) hg (hW.log (hw _ hd).ne')
  change HasFDerivAt (fun z => log (W (g z))) (bandHitForm S W g x) x
  exact H

theorem band_patch_height_deriv (hs : embedded_surface S)
    (hf : bandPathFrame S M δ i x p n s a) {j : ℝ} (hj : j ∈ s) (hne : j ≠ 0) :
    ∃ D : Form, HasFDerivAt (fun z => log |a j (p z)|) D x ∧
      bandRaise x D = bandPatchY p a x j - bandR S x := by
  obtain ⟨hx,⟨_,hz,ho,ha,hv⟩,_,hpx,hpc,hm,he,hd⟩ := hf
  have hzero := (hv.self_of_nhdsWithin hx.1.1).2.1
  have h0 : a j (p x) ≠ 0 := by
    rw [hpx]
    exact (ho.injOn.ne hj hz hne).trans_eq hzero
  have hc := (show ContDiffAt ℝ 1 (a j) (p x) by rw [hpx]; exact ha _ hj).comp x hpc
  have hl := (((hc.abs h0).log (abs_ne_zero.mpr h0)).differentiableAt one_ne_zero).hasFDerivAt
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hp := hpc.norm ℝ (norm_pos_iff.mp hr)
  have hR := ((hp.log hr.ne').differentiableAt one_ne_zero).hasFDerivAt
  have heq : bandRaise x (fderiv ℝ (fun z => log ‖p z‖) x) = bandR S x :=
    band_raise_surface hs hpx hm he hd (f := fun z => log ‖z‖) hR
  refine ⟨_,hl,?_⟩
  have H := (hl.add hR).congr_of_eventuallyEq
    (f₁ := fun z => log (|(a j ∘ p) z| * ‖p z‖)) (by
      filter_upwards [hc.continuousAt.eventually_ne h0,
        hp.continuousAt.eventually (lt_mem_nhds hr)] with z hz hz'
      exact log_mul (abs_ne_zero.mpr hz) hz'.ne')
  unfold bandPatchY bandHeightForm
  rw [H.fderiv,map_add,heq,add_sub_cancel_right]

end RemovableSingularityLean.Weights
