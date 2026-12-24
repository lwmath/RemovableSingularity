/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module


public import RemovableSingularityLean.Weights.BandCoreCosts
public import RemovableSingularityLean.Weights.BandLostMass

/-!
# Mass discarded after a positive level

§6. The end estimate with the fourth inverse power and
the transition estimate with the second power suffice on the
strict core, including the upper boundary of the transition.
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
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}
variable {η : ℝ} {φ : ℝ → ℝ}
variable {K : ℝ}
variable {D H τ : ℝ} {V : E3 → ℝ}

theorem band_loss_next (hs : embedded_surface S) (hp : proper_in S P₀)
    (hM : 400 * ((i+1+1 : ℕ) : ℝ) ≤ M)
    (hw : ∀ x ∈ countDomain S M δ (i+1), 0 < V x)
    (hi : IntegrableOn V (countCore S M δ (i+1)) radialMeasure)
    (hend :
      ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-4 : ℝ)
      IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ)
    (hrim :
      ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, relativeCurvatureRadius S x ≤ 2 * bandCutoff (δ (i+1)*M)) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-2 : ℝ)
      IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ) :
    (∫ x in countCore S M δ (i+1) \ (countInterior S M δ (i+1) ∩ countBand M (i+1+1)),
      V x ∂radialMeasure) ≤ τ + τ := by
  let R := countCore S M δ (i+1)
  have hR := count_core_measurable hs hp M δ (i+1)
  have hsub := count_core_subset S M δ (i+1)
  apply band_lost_mass hM (fun x hx => (hw x (hsub hx)).le) hi
  · let U := {x ∈ R | M / 4 ≤ |logRadius x - M|}
    have hl : Measurable logRadius := measurable_norm.log.neg
    have hu : MeasurableSet U := hR.inter (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hl.sub_const M)))
    have hU : U ⊆ R := fun _ hx => hx.1
    obtain ⟨hg,hg'⟩ := hend U hu (hU.trans hsub) (fun _ hx => hx.2)
    exact (band_core_cost hs (by norm_num : (-4:ℝ) ≤ 0) hw hi hu hU hg).trans hg'.le
  let t := 2 * bandCutoff (δ (i+1)*M)
  let U := {x ∈ R | i+1 ≠ 0 ∧ relativeCurvatureRadius S x ≤ t}
  have he : U = R ∩ ((↑) : S → E3) '' {z : S | relativeCurvatureRadius S z ≤ t} := by
    ext x
    exact ⟨fun hx => ⟨hx.1,⟨x,hx.1.1.1⟩,hx.2.2,rfl⟩,by
      rintro ⟨hx,z,hz,rfl⟩
      exact ⟨hx,by omega,hz⟩⟩
  have hd : Measurable (fun z : S => relativeCurvatureRadius S z) :=
    (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
  have hu : MeasurableSet U := he.symm ▸ hR.inter
    ((measurableSet_gap_surface hs).subtype_image (measurableSet_le hd (measurable_const (a := t))))
  have hU : U ⊆ R := fun _ hx => hx.1
  obtain ⟨hg,hg'⟩ := hrim U hu (hU.trans hsub) (fun _ hx => hx.2.2)
  exact (band_core_cost hs (by norm_num : (-2:ℝ) ≤ 0) hw hi hu hU hg).trans hg'.le


end RemovableSingularityLean.Weights
