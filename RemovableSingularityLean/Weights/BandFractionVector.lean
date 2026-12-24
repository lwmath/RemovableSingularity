/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionUpdate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The raised derivative in the actual edge variables

§6. The partially admitted mean becomes
the entry mean in the ordered line operator. This calculation
is pointwise before integrating in either mass or bias.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Form" => E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {k : ℝ → ℝ} {θ T y r : ℝ} {u : Bias}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_fraction_vector (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hu : Set.InjOn (fun b => entryTime 0 b u) s)
    (hr : 0 ≤ r) (θ : ℝ) (hk : ContDiff ℝ 1 k) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let m := fun b => w b x
    let t := fun z => entryTime 0 (a y z) u
    let σ := fun z => (∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z) + r * w y z
    let U := fun z => -log (σ z * t z ^ θ)
    let V := fun b => bandRaise x (bandHitForm S W (bandHit p n a b) x) - θ • bandR S x
    let H := entryMean s m V 0 y u (r * m y)
    let Y := bandRaise x (bandHeightForm p a x y)
    DifferentiableAt ℝ (fun z => k (U z) * (w y z / σ z)) x ∧
    bandRaise x (fderiv ℝ (fun z => k (U z) * (w y z / σ z)) x) =
      (m y / σ x) • (k (U x) • (V y-H) - deriv k (U x) • (H + θ • Y)) := by
  intro w m t σ U V H Y
  have hd := band_fraction_update hS hx hf hw hreg hy hne hu hr θ hk
  let R := fderiv ℝ (fun z => log ‖p z‖) x
  let V₀ := fun b => bandHitForm S W (bandHit p n a b) x - θ • R
  have he : (fun b => bandRaise x (V₀ b)) = V := by
    obtain ⟨hpx,hpc,hm,he,hdp,_⟩ := hf
    have hr' : 0 < ‖p x‖ := by rwa [hpx]
    have hb := (((hpc.norm ℝ (norm_pos_iff.mp hr')).log hr'.ne').differentiableAt
      one_ne_zero).hasFDerivAt
    have he' : bandRaise x R = bandR S x :=
      band_raise_surface hS hpx hm he hdp (f := fun z => log ‖z‖) hb
    funext b
    unfold V₀ V
    rw [map_sub,map_smul,he']
  have hh : bandRaise x (bandFractionMean s m V₀ y u (r*m y)) = H := by
    rw [band_fraction_raise,he]
  refine ⟨hd.differentiableAt,?_⟩
  let H₀ := bandFractionMean s m V₀ y u (r*m y)
  have he' : fderiv ℝ (fun z => k (U z) * (w y z / σ z)) x =
      (m y / σ x) • (k (U x) • (V₀ y-H₀) -
        deriv k (U x) • (H₀ + θ • bandHeightForm p a x y)) := hd.fderiv
  rw [he',map_smul,map_sub,map_smul,map_smul,map_sub,map_add,map_smul,
    congrFun he y,show bandRaise x H₀ = H from hh]

end RemovableSingularityLean.Weights
