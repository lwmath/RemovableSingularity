/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarSigns
public import RemovableSingularityLean.FiniteGenus.CollarTotal
import Mathlib.Tactic.Choose

/-!
# Determinants on the zero set of the extended field

§3. Use the fixed projection charts on the base and regular
boundary parameters on the collar. The resulting sign sum is bounded
on the finite zero set supplied by `collared_superlevel`.
-/

public section

open Set Metric Filter Topology

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {hs : embedded_surface S} {U : E3 × E3 → ℝ} {e : E3}
variable {R t δ c : ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "u" => (fun x : E3 => U (x, e))
local notation "X" => cutField hs u 1
local notation "g" => roundedCut u t R δ
local notation "D" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x ≤ 0)
local notation "Y" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x = 0)
local notation "η" => outerNormal hs g
local notation "M" => collaredCut D Y
local notation "V" => gluedField X η c
local notation "F" => (Set.ofPred fun z : E3 × ℝ => z ∈ M ∧ V z = 0)
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u
local notation "K" => (Set.ofPred fun x : E3 => x ∈ Z ∧ t ≤ u x)

/-- For the same rounded cut and cutoff, one assignment realizes both
local determinant formulas. Every zero has nonzero determinant. The
identification of the signs with local indices is a separate step. -/
theorem boundary_faces.glued_zero_determinants
    (hfaces : boundary_faces hs R X η Y)
    (hR : 0 < R) (hr : regular_radius S 0 R) (hδ : 0 < δ) (hc : 0 < c)
    (hn : ∀ x ∈ Y, X x ≠ 0 ∧ ‖η x‖ = 1)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ x ∈ Z, dist x 0 < R)
    (hsimple : ∀ q ∈ B, simple_spherical_rim_zero S R U e q.val)
    {φ : E3 → Plane → E3} {Q : E3 → E3 →L[ℝ] Plane}
    (hdet : ∀ x ∈ Z, let P := fun a => Q x (V (φ x a, 0))
                     P 0 = 0 ∧ ContDiffAt ℝ 1 P 0 ∧ (fderiv ℝ P 0).det < 0)
    (h : (F).Finite)
    (hsum : ∀ J : E3 × ℝ → ℝ, (∀ x ∈ K, J (x, 0) < 0) →
      (∑ z ∈ h.toFinset, determinant_sign (J z)) ≤ ((B).ncard : ℤ) - (K).ncard) :
    ∃ J : E3 × ℝ → ℝ,
      (∀ x, J (x, 0) = (fderiv ℝ (fun a => Q x (V (φ x a, 0))) 0).det) ∧
      (∀ z ∈ F, z.2 ≠ 0 → z.2 = 1 / 2 ∧ ∃ (γ : ℝ → E3) (s : ℝ),
        γ s = z.1 ∧ ContDiffAt ℝ 2 γ s ∧ deriv γ s ≠ 0 ∧ (∀ᶠ r in 𝓝 s, γ r ∈ Y) ∧
        let P := collarInParameter X η γ
        let L := fderiv ℝ P (s, z.2)
        let Mγ : Matrix (Fin 2) (Fin 2) ℝ :=
          !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]
        P (s, z.2) = 0 ∧ DifferentiableAt ℝ P (s, z.2) ∧
        J z = Mγ.det ∧ J z ≠ 0 ∧
        determinant_sign (J z) = determinant_sign (deriv (rimComponent X γ) s)) ∧
      (∀ z ∈ F, J z ≠ 0) ∧
      (∑ z ∈ h.toFinset, determinant_sign (J z)) ≤ ((B).ncard : ℤ) - (K).ncard := by
  classical
  have hp := fun (z : E3 × ℝ) (hz : z ∈ F ∧ z.2 ≠ 0) =>
    hfaces.product_zero_det hR hr one_ne_zero (fun x hx => (hn x hx).1)
      (fun x hx => (hn x hx).2) hN hoff hsimple (z := z)
      (hz.1.1.resolve_left (fun hb => hz.2 hb.2)).1 hz.2 hz.1.2
  choose γ s hγ using fun z hz => (hp z hz).2
  let J := fun z : E3 × ℝ =>
    if hz : z ∈ F ∧ z.2 ≠ 0 then
      let L := fderiv ℝ (collarInParameter X η (γ z hz)) (s z hz, z.2)
      (!![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]).det
    else (fderiv ℝ (fun a => Q z.1 (V (φ z.1 a, 0))) 0).det
  have hb (x : E3) : J (x, 0) = (fderiv ℝ (fun a => Q x (V (φ x a, 0))) 0).det :=
    dite_eq_right (fun hz => hz.2 rfl)
  have hneg (x) (hx : x ∈ K) : J (x, 0) < 0 := by
    rw [hb]
    exact (hdet x hx.1).2.2
  refine ⟨J, hb, ?_, ?_, hsum J hneg⟩
  · intro z hz ha
    have h' := And.intro hz ha
    obtain ⟨he, hreg, hv, hy, hzero, hd, hne, _, hsign⟩ := hγ z h'
    rw [show J z = _ from dite_eq_left h']
    exact ⟨(hp z h').1, γ z h', s z h', he, hreg, hv, hy, hzero, hd, rfl, hne, hsign⟩
  · rintro ⟨x, a⟩ hz
    by_cases ha : a = 0
    · subst a
      have hx : x ∈ D := hz.1.elim (fun h => h.1) (fun h => ⟨h.1.1, h.1.2.le⟩)
      have hw := roundedCut_subset hδ hx
      have hzero : V (x, 0) = 0 := hz.2
      rw [gluedField_base, seamField_eq_zero hc] at hzero
      exact (hneg x ⟨(cutField_zero_iff hs hw.1 one_ne_zero).mp hzero, hw.2⟩).ne
    · have h' : (x, a) ∈ F ∧ (x, a).2 ≠ 0 := ⟨hz, ha⟩
      obtain ⟨_, _, _, _, _, _, hne, _⟩ := hγ (x, a) h'
      exact (show J (x, a) = _ from dite_eq_left h').trans_ne hne

end RemovableSingularityLean.FiniteGenus
