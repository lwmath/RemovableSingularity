/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPatchRec
public import RemovableSingularityLean.Weights.BandRecIncrement

/-!
# Variation of the normalized gradient on a lifted path

§6. The frames use the same labels along the path and may
include entries outside the cutoff. The bounds on the endpoint
fields and the logarithmic speeds are kept separate from the
constant of the kernel.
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

local notation "I" => Set.Icc (0:ℝ) 1

@[expose] def bandPathFrame (S : Set E3) (M : ℝ) (δ : ℕ → ℝ) (i : ℕ) (x : E3)
    (p n : E3 → E3) (s : Finset ℝ) (a : ℝ → E3 → ℝ) : Prop :=
  x ∈ countDomain S M δ (i+1) ∧ bandPatch S (bandLength (δ (i+1)*M)) x n s a ∧
  (∀ y ∈ s, bandPoint x (n x) (a y x) ∈ countDomain S M δ i) ∧
  p x = x ∧ ContDiffAt ℝ 1 p x ∧ (∀ᶠ z in 𝓝 x, p z ∈ S) ∧
  (∀ᶠ z in 𝓝[S] x, p z = z) ∧ HasFDerivAt p (svProj (gapBaseNormal S x x)) x

theorem band_path_rec (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S U : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
      {θ c J β B ρ : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p n : ℝ → E3 → E3}
      {a : ℝ → ℝ → E3 → ℝ}, embedded_surface S →
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c →
      let L := δ (i+1)*M
      let Φ := countPhi S W k θ L J
      let P := fun t j => a t j (X t)
      let m := fun t => bandMass W (X t) (n t (X t))
      let V := fun t => bandPatchV S W θ (p t) (n t) (a t) (X t)
      let Y := fun t => bandPatchY (p t) (a t) (X t)
      let R := fun t => bandR S (X t)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) (n t) s (a t)) → 0 ≤ β →
      (∀ j ∈ s, DifferentiableOn ℝ (fun t => log (m t (P t j))) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log (m t (P t j))) I t| ≤ β) →
      (∀ j ∈ s, j ≠ 0 → DifferentiableOn ℝ (fun t => log |P t j|) I ∧
        ∀ t ∈ I, |derivWithin (fun t => log |P t j|) I t| ≤ β) →
      0 < B → (∀ j ∈ s, ‖V 0 j‖ ≤ B) → (∀ j ∈ s, j ≠ 0 → ‖Y 0 j‖ ≤ B) →
      ‖R 0‖ ≤ B → 0 ≤ ρ → (∀ j ∈ s, ‖V 0 j - V 1 j‖ ≤ ρ) →
      (∀ j ∈ s, j ≠ 0 → ‖Y 0 j - Y 1 j‖ ≤ ρ) → ‖R 0 - R 1‖ ≤ ρ →
      let F := countWeight U W Φ c
      ‖bandZ S F ((1-c)*θ) (X 0) - bandZ S F ((1-c)*θ) (X 1)‖ ≤
        ‖bandZ S W θ (X 0) - bandZ S W θ (X 1)‖ + 3*c*(B*(C*β) + ρ) := by
  obtain ⟨C,hC,h⟩ := band_moving_path hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro S U M δ i W θ c J β B ρ s X p n a hS hw hreg hθ hθ' hJ hc L Φ P m V Y R
    hz hf hβ hmass hdist hB hv hy hr hρ dv dy dr F
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have h0 (t) (ht : t ∈ I) : P t 0 = 0 :=
    ((hf t ht).2.1.2.2.2.2.self_of_nhdsWithin (hf t ht).1.1.1).2.1
  have hP (t) (ht : t ∈ I) : StrictMonoOn (P t) s := (hf t ht).2.1.2.2.1
  have hm (t) (ht : t ∈ I) : ∀ y ∈ s.image (P t), 0 < m t y := by
    intro y h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact hw _ ((hf t ht).2.2.1 _ hb)
  obtain ⟨hH,hA,hK⟩ := h (V := V) (Y := Y) (R := R) (hf 0 z).2.1.2.1 h0 hP hm hβ
    hmass hdist hB hv hy hr hρ dv dy dr hθ hθ' hJ (show 0 < bandLength L from exp_pos _) L
  have he (t) (ht : t ∈ I) :=
    band_patch_rec hS (hf t ht).1 (hf t ht).2.1 (hf t ht).2.2.1
      (hf t ht).2.2.2.1 (hf t ht).2.2.2.2.1 (hf t ht).2.2.2.2.2.1
      (hf t ht).2.2.2.2.2.2.1 (hf t ht).2.2.2.2.2.2.2 hw hreg hθ
      (zero_lt_one.trans_le hJ) hk.continuous hs hn hone hz
  unfold F Φ
  rw [he 0 z,he 1 o]
  exact band_rec_increment hc hθ.le hθ' hH hA hK

end RemovableSingularityLean.Weights
