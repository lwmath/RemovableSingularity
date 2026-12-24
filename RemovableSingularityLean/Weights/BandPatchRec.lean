/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPatch
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The weight recursion on a common enlarged list

§6. The moving list can include entries beyond the cutoff.
Only the entries in the counting interval have to exhaust the hits.
All labels must stay in the preceding domain.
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

@[expose] noncomputable def bandPatchV (S : Set E3) (W : E3 → ℝ) (θ : ℝ)
    (p n : E3 → E3) (a : ℝ → E3 → ℝ) (x : E3) (y : ℝ) : E3 :=
  bandRaise x (bandHitForm S W (bandHit p (n ∘ p) (fun j => a j ∘ p) y) x) - θ • bandR S x

@[expose] noncomputable def bandPatchY (p : E3 → E3) (a : ℝ → E3 → ℝ) (x : E3) (y : ℝ) : E3 :=
  bandRaise x (bandHeightForm p (fun j => a j ∘ p) x y)

theorem band_patch_rec (hs : embedded_surface S) (hx : x ∈ countDomain S M δ (i+1))
    (hf : bandPatch S (bandLength (δ (i+1)*M)) x n s a)
    (hu : ∀ y ∈ s, bandPoint x (n x) (a y x) ∈ countDomain S M δ i)
    (hpx : p x = x) (hpc : ContDiffAt ℝ 1 p x) (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (he : ∀ᶠ z in 𝓝[S] x, p z = z) (hd : HasFDerivAt p (svProj (gapBaseNormal S x x)) x)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hθ : 0 < θ) (hJ : 0 < J) (hk : Continuous k)
    (hsupp : Function.support k ⊆ Icc (-1) 1) (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hz : 0 < countNormalizer U W (countPhi S W k θ (δ (i+1)*M) J) c) :
    let L := δ (i+1)*M
    let g := scaledKernel k L J
    let T := bandLength L
    let b := fun y => a y x
    let m := bandMass W x (n x) ∘ b
    let F := countWeight U W (countPhi S W k θ L J) c
    let I := ∫ u, bandH g θ s b m T (bandPatchV S W θ p n a x) u ∂biasMeasure
    let D := ∫ u, bandA g θ s 0 b m T (bandPatchY p a x) u ∂biasMeasure
    let K := ∫ u, bandTerminal g θ s b m T u ∂biasMeasure
    bandZ S F ((1-c)*θ) x = bandZ S W θ x - c • I + (c*θ) • D + (c*θ*K) • bandR S x := by
  obtain ⟨hn',hi,ho,ha,hv⟩ := hf
  let b := fun j => a j ∘ p
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hmem⟩
  have hv' := ht.eventually hv
  have h0 : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hr := hpc.norm ℝ (norm_pos_iff.mp h0)
  have hc : ∀ y ∈ s, ContDiffAt ℝ 1 (b y) x ∧
      ContDiffAt ℝ 1 (bandHit p (n ∘ p) b y) x ∧
      (∀ᶠ z in 𝓝 x, bandHit p (n ∘ p) b y z ∈ S) ∧
      bandHit p (n ∘ p) b y x ∈ countDomain S M δ i := by
    intro y hy
    have h₁ := (show ContDiffAt ℝ 1 (a y) (p x) by rw [hpx]; exact ha _ hy).comp x hpc
    have h₂ := (show ContDiffAt ℝ 1 n (p x) by rwa [hpx]).comp x hpc
    refine ⟨h₁,hpc.add ((h₁.mul hr).smul h₂),hv'.mono (fun _ H => H.2.2.1 _ hy),?_⟩
    simpa only [bandHit,b,Function.comp_apply,hpx] using hu y hy
  obtain ⟨hm,hv₁⟩ := band_hit_deriv hs hc hw hreg
  have hinj : Set.InjOn (fun y => b y x) s := by
    simpa only [b,Function.comp_apply,hpx] using ho.injOn
  have heq : ∀ᶠ z in 𝓝 x, b 0 z = 0 := hv'.mono fun _ h => h.2.1
  have hy (y) (hy : y ∈ s) (hy0 : y ≠ 0) : HasFDerivAt
      (fun z => log (|b y z| * ‖p z‖)) (bandHeightForm p b x y) x := by
    have hne := (hinj.ne hy hi hy0).trans_eq heq.self_of_nhds
    exact ((((hc y hy).1.abs hne).mul hr).log
      (mul_ne_zero (abs_ne_zero.mpr hne) h0.ne')).differentiableAt one_ne_zero |>.hasFDerivAt
  have H := band_vector_rec (n := n ∘ p) hs hpx hmem he hd hθ hJ hk hsupp hn hone hi hinj heq
    (hv'.mono fun _ h => h.2.2.2) hm (fun y hy => (hc y hy).1.continuousAt)
    (hr.continuousAt.eventually (lt_mem_nhds h0))
    ((hr.log h0.ne').differentiableAt one_ne_zero).hasFDerivAt hv₁ hy (hv'.mono fun _ h => h.1) hz
  simp only [b,Function.comp_apply,hpx] at H
  exact H

end RemovableSingularityLean.Weights
