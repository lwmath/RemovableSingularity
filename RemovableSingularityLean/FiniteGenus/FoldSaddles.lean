/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.IndexGlued
public import RemovableSingularityLean.FiniteGenus.FoldIndex
import RemovableSingularityLean.FiniteGenus.FoldStripChart
import RemovableSingularityLean.FiniteGenus.FoldBaseChart
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# Winding sum on the regular cut

§3. Use the same positive cut, cutoff, base charts and
boundary parameters as in the small-circle calculation. Transfer
the windings to a continuous outward tangent field on a compact
regular surface. No Euler characteristic formula is used here.
-/

public section

open Set Metric Filter Topology ContinuousMap

namespace RemovableSingularityLean.FiniteGenus

/-- At height one the vertical vector is tangent to the two regular
equations and strictly outward for the remaining inequality. The sum
uses the actual zeros of the field and the corresponding local windings. -/
@[expose] def outward_winding_sum (A : Set (E3 × ℝ)) (W : E3 × ℝ → E3 × ℝ)
    (j : ℤ) : Prop :=
  IsCompact A ∧ ContinuousOn W A ∧
  (∀ z ∈ A, ∃ H : E3 × ℝ → ℝ × ℝ,
    (∀ᶠ y in 𝓝 z, y ∈ A ↔ H y = 0 ∧ y.2 ≤ 1) ∧
    ContDiffAt ℝ 1 H z ∧ Function.Surjective (fderiv ℝ H z) ∧
    fderiv ℝ H z (W z) = 0 ∧ (z.2 = 1 → W z = (0, 1))) ∧
  ∃ (h : {z ∈ A | W z = 0}.Finite) (I : E3 × ℝ → ℤ),
    (∀ z ∈ A, W z = 0 → field_winding A W z (I z)) ∧
    ∑ z ∈ h.toFinset, I z = j

variable {S : Set E3} {U : E3 × E3 → ℝ} {e : E3} {R t : ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "u" => (fun x : E3 => U (x, e))
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u
local notation "K" => (Set.ofPred fun x : E3 => x ∈ Z ∧ t ≤ u x)

/-- A regular outward field on a model homotopy equivalent to the
positive superlevel. The winding sum is at most the rim count minus
the number of retained saddles. -/
theorem folded_saddle_winding (hs : embedded_surface S) {ℓ : ℝ → E3 → ℝ}
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R u t) (hcompact : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ x ∈ Z, dist x 0 < R) (hb : (B).Finite) (hk : (K).Finite)
    (hsimple : ∀ q ∈ B, simple_spherical_rim_zero S R U e q.val)
    (hgrad : ∀ x ∈ Z, gradient u x ≠ 0)
    (hgraph : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ℓ (u y) y = 0)
    (hℓ : ∀ x ∈ Z, ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hc : ∀ x ∈ Z, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x))
    (hτ : ∀ x ∈ Z, fderiv ℝ (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x) (0, 1) < 0)
    (hd : ∀ x ∈ Z, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, u x))
    (hhess : ∀ x ∈ Z, ∃ (n : E3) (φ : Plane → E3) (b : Module.Basis (Fin 2) ℝ Plane),
      normal_chart S x n φ ∧ (Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (b i) (b j)).det < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let g := roundedCut u t R δ
      let A := foldedCut S g
      Nonempty ((superlevel S 0 R u t) ≃ₕ A) ∧
      ∃ (c : ℝ) (j : ℤ), 0 < c ∧
        outward_winding_sum A (foldedField hs g u 1 c) j ∧
        j ≤ ((B).ncard : ℤ) - (K).ncard := by
  obtain ⟨φ, Q, d, hd0, hchart, hall⟩ :=
    collared_saddle_winding hs h0 hR hr ht hcompact hu hN hoff hb hk hsimple hgrad
      hgraph hℓ hc hτ hd hhess
  refine ⟨d, hd0, ?_⟩
  intro δ hδ hsmall g A
  let X := cutField hs u 1
  let D := {x ∈ S | g x ≤ 0}
  let Y := {x ∈ S | g x = 0}
  let M := collaredCut D Y
  let η := outerNormal hs g
  obtain ⟨hm, ⟨he⟩, _, c, hc0, hcut, hv, hout, ⟨h, I, hi, hrim, hbase, hsum⟩, _⟩ :=
    hall δ hδ hsmall
  let V := gluedField X η c
  let W := foldedField hs g u 1 c
  have hg (x) (hx : x ∈ D) : ContDiffAt ℝ 1 g x :=
    roundedCut_contDiffAt (hu _ (roundedCut_subset hδ hx).1) (fun he => h0 (he ▸ hx.1))
  have hu' (x) (hx : x ∈ D) :
      ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x :=
    (hN x (roundedCut_subset hδ hx).1).comp (f := fun y => (y, e)) x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hn (x) (hx : x ∈ Y) : surfaceProjection hs x (gradient g x) ≠ 0 := by
    intro hz
    have hη : η x = 0 := by simp [η, outerNormal, hz]
    have h₁ : collarSplit (η x) (V (x, 1)) = (0, 1) := hout x hx
    simp [hη, collarSplit] at h₁
  have he' : A ≃ₜ M := foldedCutHomeomorph hg
  have : CompactSpace M := isCompact_iff_compactSpace.mp hm
  obtain ⟨h', heq⟩ := foldedField_sum hs hn hcut h
  refine ⟨⟨he.trans he'.symm.toHomotopyEquiv⟩, c, _, hc0, ?_, hsum⟩
  refine ⟨isCompact_iff_compactSpace.mpr he'.symm.compactSpace,
    foldedField_continuous hs hg hn hu' hcut hv, ?_, h', I ∘ foldBack, ?_, heq I⟩
  · intro z hz
    obtain ⟨f, _, hh, hdiff, hsur, htan⟩ := foldedField_tangent hs hg hn hcut hz
    refine ⟨fun y => (f y.1, foldLevel g y), hh, hdiff, hsur, htan, ?_⟩
    rintro ha
    have ha' : 0 ≤ z.2 := by rw [ha]; exact zero_le_one
    rw [foldedField_strip hz hn hcut ha']
    have hy := foldedCut_edge hz ha'
    have htop : z = (z.1, (1 : ℝ)) := Prod.ext rfl ha
    exact (congrArg (fun y => collarSplit (η z.1) (V y)) htop).trans (hout _ hy)
  intro z hz hz0
  have hy : foldBack z ∈ {y ∈ M | V y = 0} :=
    ⟨foldBack_mem hz, (foldedField_zero hz hn hcut).mp hz0⟩
  change field_winding A W z (I (foldBack z))
  by_cases ha : (foldBack z).2 = 0
  · have hx := hbase _ hy ha
    obtain ⟨hmz, hxg, ⟨n, hφ⟩, _, hw⟩ := hi _ hx
    obtain ⟨_, hQ, hinv⟩ := hchart _ hx.1
    let x := (foldBack z).1
    let θ := fun p : Plane => (φ x p, -√(-g (φ x p)))
    have hez : θ 0 = z := by
      have hh := foldLift_foldBack hz
      rw [ha, zero_sub] at hh
      unfold θ
      rw [show φ x 0 = x from hφ.2.1]
      exact hh
    have hi' : (x, (0 : ℝ)) = foldBack z := Prod.ext rfl ha.symm
    rw [← hi', ← hez]
    obtain ⟨htθ, hinj, hp⟩ :=
      foldedField_base_chart hs hn hcut hg hc0 hu' hxg hφ hQ hinv hmz.2
    let b := (LinearEquiv.ofFinrankEq ℂ Plane (R := ℝ)
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
    refine field_winding_of_chart (x := 0) (θ := θ) b htθ hinj ?_ hp ?_
    · rw [hez]
      exact hz0
    · simpa only [zero_add] using hw b
  · obtain ⟨ha', γ, s, hγ, hreg, hvel, hmem, _, hw⟩ := hrim _ hy ha
    have hpos : 0 < z.2 := by
      by_contra! hle
      exact ha (max_eq_right hle)
    have hback : foldBack z = z := Prod.ext rfl (max_eq_left hpos.le)
    have hez : (γ s, (1 : ℝ) / 2) = z :=
      Prod.ext hγ (ha'.symm.trans (congrArg Prod.snd hback))
    rw [ha'] at hw
    have hp := foldedField_strip_chart hs hn hcut (fun x hx => hg x ⟨hx.1, hx.2.le⟩)
      hreg hvel hmem
    have hzero : W (γ s, 1 / 2) = 0 := by rw [hez]; exact hz0
    have hh := field_winding_strip (A := A) (W := W) hreg hvel hzero hp hw
    rw [hez] at hh
    exact hh

end RemovableSingularityLean.FiniteGenus
