/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionVector
public import RemovableSingularityLean.OrderedLine.OperatorBounds
import Mathlib.Tactic.Ring

/-!
# Splitting the differentiated jump density

§6. Contract the raised derivative with the separation
gradient using the negative divergence sign. At fixed fraction
the entering weight is the Jacobian of the mass substitution.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Form" => E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {k : ℝ → ℝ} {θ T y r : ℝ} {u : Bias}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

@[expose] noncomputable def bandKernelTerm (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ : ℝ) (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) (Y V : ℝ → E3)
    (y : ℝ) (u : Bias) (q : ℝ) : ℝ :=
  entryDensity s m (deriv k) θ 0 y u q *
    P (Y y) (entryMean s m V 0 y u q + θ • Y y)

theorem band_fraction_contraction (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hu : Set.InjOn (fun b => entryTime 0 b u) s)
    (hr : 0 ≤ r) (θ : ℝ) (hk : ContDiff ℝ 1 k)
    (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let m := fun b => w b x
    let t := fun z => entryTime 0 (a y z) u
    let σ := fun z => (∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z) + r * w y z
    let U := fun z => -log (σ z * t z ^ θ)
    let V := fun b => bandRaise x (bandHitForm S W (bandHit p n a b) x) - θ • bandR S x
    let Y := fun b => bandRaise x (bandHeightForm p a x b)
    let Q := fun (_ : Bias) (_ b : ℝ) => (InnerProductSpace.toDual ℝ E3).symm (P (Y b))
    let g := fun z => k (U z) * (w y z / σ z)
    DifferentiableAt ℝ g x ∧
      -P (Y y) (bandRaise x (fderiv ℝ g x)) =
        m y * (bandKernelTerm s m k θ P Y V y u (r*m y) -
          edgeIntegrand s m k θ Q V 0 y u (r*m y)) := by
  intro w m t σ U V Y Q g
  obtain ⟨hd,hv⟩ := band_fraction_vector hS hx hf hw hreg hy hne hu hr θ hk
  let H := entryMean s m V 0 y u (r * m y)
  have he : bandRaise x (fderiv ℝ g x) =
      (m y / σ x) • (k (U x) • (V y-H) - deriv k (U x) • (H + θ • Y y)) := hv
  have ht : t x = entryTime 0 y u := by unfold t; rw [hf.2.2.2.2.2.2.2.2.2.1 y hy]
  have hs : σ x = entryMass s m 0 y u (r*m y) := by
    have hh := (band_fraction_order hf hy hu).self_of_nhds
    unfold σ t
    rw [hh]
    rfl
  have hQ (v : E3) : ⟪Q u 0 y,v⟫ = P (Y y) v := InnerProductSpace.toDual_symm_apply
  refine ⟨hd,?_⟩
  rw [he,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  unfold bandKernelTerm edgeIntegrand entryDensity
  rw [hQ]
  unfold U H
  rw [ht,hs]
  ring

end RemovableSingularityLean.Weights
