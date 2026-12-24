/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelTraces

/-!
# Differentiation of the actual label average at regular endpoints

§6. The derivative is the bias average of the
fixed-bias derivatives plus all upper and lower traces. This
statement requires differentiability of the clipped endpoints
at the base point, without requiring that they be distinct.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_label_average_derivative (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hk : Continuous k) (hi : Integrable k)
    (θ : ℝ) (ht : 0 < T) (hr : bandLabelRegular s a T y x) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let d := fun u => fderiv ℝ (bandLabel s W p n a k θ T y u) x
    Integrable d biasMeasure ∧
      HasFDerivAt (bandLabelAverage s W p n a k θ T y)
        ((∫ u, d u ∂biasMeasure) + bandLabelTrace s a w k θ T y x) x := by
  intro w d
  have hc := hf.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 := hf.2.2.2.2.2.2.2.1
  have hay := (hf.2.2.2.2.2.2.2.2.2.1 y hy).trans_ne hne
  have hd (c) (hb : c ∈ s) : ContDiffAt ℝ 1 (w c) x :=
    hreg _ _ (hc c hb).2.1 (hc c hb).2.2.1 (hc c hb).2.2.2
  have hp (c) (hb : c ∈ s) : 0 < w c x :=
    hw (bandHit p n a c x) (hc c hb).2.2.2
  have hv := band_label_traces h0 hy hne (fun c hb => (hc c hb).1) hay hd hp hk hi θ hr
  refine (band_traced_congr (F := fun z u => bandLabel s W p n a k θ T y u z)
    (K := bandLabelAverage s W p n a k θ T y) hv ?_ ?_).2
  · filter_upwards [band_label_order hf hw hreg] with z hz
    exact fun u => band_label_gates hz.1 h0 hz.2.1 hy hne (fun c => w c z) k θ ht u
  · exact (band_label_average hf hw hreg hy hne hi θ ht).mono fun _ hz => hz.2

end RemovableSingularityLean.Weights
