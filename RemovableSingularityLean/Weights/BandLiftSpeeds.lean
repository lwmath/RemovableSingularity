/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathSpeed
public import RemovableSingularityLean.Weights.BandPatchLog

/-!
# Uniform speeds for the actual masses and the noncentral heights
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

theorem band_lift_speeds (hs : embedded_surface S)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    {q : ℝ → E3 → E3}
    (hf : ∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * ‖X t‖)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hV : ∀ t ∈ I, ∀ j ∈ s, ‖bandPatchV S W θ (q t) n a (X t) j‖ ≤ B)
    (hY : ∀ t ∈ I, ∀ j ∈ s, j ≠ 0 → ‖bandPatchY (q t) a (X t) j‖ ≤ B)
    (hR : ∀ t ∈ I, ‖bandR S (X t)‖ ≤ B) :
    let P := fun t j => a j (X t)
    let m := fun t => bandMass W (X t) (n (X t))
    (∀ j ∈ s, DifferentiableOn ℝ (fun t => log (m t (P t j))) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log (m t (P t j))) I t| ≤ (2*B)*ℓ) ∧
    (∀ j ∈ s, j ≠ 0 → DifferentiableOn ℝ (fun t => log |P t j|) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log |P t j|) I t| ≤ (2*B)*ℓ) := by
  intro P m
  have hX : MapsTo X I S := fun t ht => (hf t ht).1.1.1
  have he (t) (ht : t ∈ I) := (hf t ht).2.2.2.2.2.2.1
  constructor
  · intro j hj
    suffices H : ∀ t ∈ I, DifferentiableWithinAt ℝ (fun u => log (m u (P u j))) I t ∧
        |derivWithin (fun u => log (m u (P u j))) I t| ≤ (2*B)*ℓ from
      ⟨fun t ht => (H t ht).1,fun t ht => (H t ht).2⟩
    intro t ht
    have H := band_patch_mass_deriv hs (hf t ht) hw hreg hj
    refine band_path_speed (f := fun z => log (bandMass W z (n z) (a j z)))
      ht hX (hd t ht).hasDerivWithinAt (hf t ht).1.1.2.1
      (hv t ht) hℓ (he t ht) H ?_
    have h := hV t ht j hj
    unfold bandPatchV at h
    have h₂ : ‖θ • bandR S (X t)‖ ≤ B := by
      rw [norm_smul,Real.norm_of_nonneg hθ.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ').trans (hR _ ht)
    rw [two_mul]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h h₂)
  intro j hj hne
  suffices H : ∀ t ∈ I, DifferentiableWithinAt ℝ (fun u => log |P u j|) I t ∧
      |derivWithin (fun u => log |P u j|) I t| ≤ (2*B)*ℓ from
    ⟨fun t ht => (H t ht).1,fun t ht => (H t ht).2⟩
  intro t ht
  obtain ⟨D,hD,hv'⟩ := band_patch_height_deriv hs (hf t ht) hj hne
  refine band_path_speed (f := fun z => log |a j z|) ht hX (hd t ht).hasDerivWithinAt (hf t ht).1.1.2.1
    (hv t ht) hℓ (he t ht) hD ?_
  rw [hv',two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hY t ht j hj hne) (hR t ht))

end RemovableSingularityLean.Weights
