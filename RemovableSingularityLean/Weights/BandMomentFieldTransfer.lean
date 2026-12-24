/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentRelabel
public import RemovableSingularityLean.Weights.BandMomentSurfaceGerm
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Transporting the local weak equation to the moving labels

The sums use the original local representatives throughout. At a
regular point, retain the labels at the new center and use the
same Hessian columns and tangent frames there. The omitted labels
contribute neither to the field nor to its divergence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature
open scoped Topology RealInnerProductSpace ContDiff

variable {S : Set E3} {z : E3} {p q n : E3 → E3} {M θ T : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {F : E3 → E3 → ℝ} {s r : Finset ℝ} {a : ℝ → E3 → ℝ} {e : ℝ → ℝ}
  {W : E3 → ℝ} {κ : ℝ → ℝ}

theorem band_moment_reindex {X : Type*} [AddCommMonoid X]
    (hr : 0 ∈ r) (he : e 0 = 0) (hi : StrictMonoOn e r)
    (hs : ∀ b ∈ r, e b ∈ s) (f g : ℝ → X)
    (hfg : ∀ b ∈ r, b ≠ 0 → f (e b) = g b)
    (hz : ∀ y ∈ s, y ≠ 0 → y ∉ r.image e → f y = 0) :
    (∑ y ∈ s with y ≠ 0, f y) = ∑ b ∈ r with b ≠ 0, g b := by
  let I := r.filter (fun b => b ≠ 0)
  have hI : I.image e ⊆ s.filter (fun y => y ≠ 0) := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hs _ hb,(hi.injOn.ne hb hr hne).trans_eq he⟩
  rw [← Finset.sum_subset hI,Finset.sum_image
    (hi.injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  · exact Finset.sum_congr rfl fun b hb => hfg _ (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp hb).2
  intro y hy hny
  obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
  refine hz y hy hne (fun h => ?_)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
  exact hny (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,
    fun h => hne ((congrArg e h).trans he)⟩,rfl⟩)

theorem band_moment_field_transfer (hz : z ∈ S) (hx : 0 < ‖z‖) (hT : 0 < T)
    (hp : p z = z) (hp' : DifferentiableAt ℝ p z)
    (hpS : ∀ᶠ u in 𝓝 z, p u ∈ S) (hp₀ : ∀ᶠ u in 𝓝[S] z, p u = u)
    (ha : ∀ y ∈ s, ContDiffAt ℝ 1 (a y) z)
    (hf : bandFrame S M δ i z q (n ∘ q) r (fun c => a (e c) ∘ q))
    (he : e 0 = 0) (hi : StrictMonoOn e r)
    (hs : ∀ b ∈ r, e b ∈ s ∧ a (e b) z = b)
    (hret : ∀ y ∈ s, |a y z| ≤ T → y ∈ r.image e)
    (F : E3 → E3 → ℝ) (W : E3 → ℝ) (κ : ℝ → ℝ) (θ : ℝ)
    (E Z : ℝ → E3 → Fin 2 → E3) :
    let b := fun c => a (e c) ∘ q
    let h := bandHeight p a
    let h' := bandHeight q b
    let w := bandLabelAverage s W p n a κ θ T
    let v := bandLabelAverage r W q (n ∘ q) b κ θ T
    let ν := gapBaseNormal S z z
    let A := gapTangentialShape S (gapBaseNormal S z) z
    (∀ y ∈ r, y ≠ 0 → DifferentiableAt ℝ (v y) z) →
    (∑ y ∈ s with y ≠ 0, bandHeightField S (h y) (w y) z) =
      (∑ y ∈ r with y ≠ 0, bandHeightField S (h' y) (v y) z) ∧
    (∑ y ∈ s with y ≠ 0, bandHeightDensity F S (h y) (w y ∘ p) (E y) (Z y) z) =
      (∑ y ∈ r with y ≠ 0, bandHeightDensity F S (h' y) (v y) (E (e y)) (Z (e y)) z) ∧
    ∀ y ∈ r, y ≠ 0 →
      let f := E (e y) z
      let g := Z (e y) z
      bandHeightResidual F z ν f (fun j => A (f j)) (h (e y)) g =
        bandHeightResidual F z ν f (fun j => A (f j)) (h' y) g := by
  intro b h h' w v ν A hv
  have hf' := hf
  obtain ⟨hq,_,hm,hq₀,hd,_,_,hr,_⟩ := hf'
  have hw := band_moment_weights hT hr he hi (fun y hy => (hs y hy).1)
    (fun y hy => (ha y hy).continuousAt) hret hp₀ hq₀ n W κ θ
  have hmatch (y) (hy : y ∈ r) (hne : y ≠ 0) :
      bandHeightField S (h (e y)) (w (e y)) z = bandHeightField S (h' y) (v y) z ∧
      bandHeightDensity F S (h (e y)) (w (e y) ∘ p) (E (e y)) (Z (e y)) z =
        bandHeightDensity F S (h' y) (v y) (E (e y)) (Z (e y)) z ∧
      bandHeightResidual F z ν (E (e y) z) (fun j => A (E (e y) z j)) (h (e y)) (Z (e y) z) =
        bandHeightResidual F z ν (E (e y) z) (fun j => A (E (e y) z j)) (h' y) (Z (e y) z) := by
    have hh : DifferentiableAt ℝ (h (e y)) z := by
      have h₁ := ((ha _ (hs y hy).1).differentiableAt one_ne_zero).abs
        ((hs y hy).2.trans_ne hne)
      exact h₁.mul (hp'.norm ℝ (by rw [hp]; exact norm_pos_iff.mp hx))
    have hh' := (band_height_tangent hf hx hy hne ν).2.1
    have hg : h (e y) =ᶠ[𝓝[S] z] h' y := by
      filter_upwards [hp₀,hq₀] with u hu hu'
      simp only [h,h',b,bandHeight,Function.comp_apply,hu,hu']
    exact band_moment_surface_germ hz hp hp' hpS hp₀ hq hm hd hh hh' hg (hv y hy hne)
      (hw.mono fun _ H => H.1 _ hy hne) F (E (e y)) (Z (e y))
  have hzero (y) (hy : y ∈ s) (hne : y ≠ 0) (hny : y ∉ r.image e) :=
    band_moment_surface_zero (w := w y) hp hp'.continuousAt hpS
      (hw.mono fun _ H => H.2 _ hy hne hny) F (h y) (E y) (Z y)
  refine ⟨?_,?_,fun y hy hne => (hmatch y hy hne).2.2⟩
  · exact band_moment_reindex hr he hi (fun y hy => (hs y hy).1) _ _
      (fun y hy hne => (hmatch y hy hne).1)
      (fun y hy hne hny => (hzero y hy hne hny).1)
  exact band_moment_reindex hr he hi (fun y hy => (hs y hy).1) _ _
    (fun y hy hne => (hmatch y hy hne).2.1)
    (fun y hy hne hny => (hzero y hy hne hny).2)

end RemovableSingularityLean.Weights