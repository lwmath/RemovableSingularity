/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionDensity
public import RemovableSingularityLean.Weights.BandFractionMass
public import RemovableSingularityLean.Weights.BandFractionTime

/-!
# Actual moving density of an entering label

§6. For distinct entry times freeze the
preceding labels locally. Differentiate the kernel and mass ratio
at the same fraction of the moving weight.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Form" => E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {k : ℝ → ℝ} {θ T y r : ℝ} {u : Bias}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_fraction_update (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hu : Set.InjOn (fun b => entryTime 0 b u) s)
    (hr : 0 ≤ r) (θ : ℝ) (hk : ContDiff ℝ 1 k) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let m := fun b => w b x
    let t := fun z => entryTime 0 (a y z) u
    let σ := fun z => (∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z) + r * w y z
    let U := fun z => -log (σ z * t z ^ θ)
    let R := fderiv ℝ (fun z => log ‖p z‖) x
    let V := fun b => bandHitForm S W (bandHit p n a b) x - θ • R
    let H := bandFractionMean s m V y u (r * m y)
    let Y := bandHeightForm p a x y
    HasFDerivAt (fun z => k (U z) * (w y z / σ z))
      ((m y / σ x) • (k (U x) • (V y-H) - deriv k (U x) • (H + θ • Y))) x := by
  intro w m t σ U R V H Y
  let V₀ := fun b => bandHitForm S W (bandHit p n a b) x
  have hc := hf.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 := hf.2.2.2.2.2.2.2.1
  obtain ⟨hm,hv⟩ := band_hit_deriv hS hc hw hreg
  have hσ : ∀ᶠ z in 𝓝 x, σ z = entryMass s (fun b => w b z) 0 y u (r * w y z) := by
    filter_upwards [band_fraction_order hf hy hu] with z hz
    unfold σ t
    rw [hz]
    rfl
  have hs : ∀ᶠ z in 𝓝 x, 0 < σ z := by
    filter_upwards [hσ,hm] with z hz hm'
    rw [hz]
    exact entryMass_pos hm' h0 hne u (mul_nonneg hr (hm' y hy).le)
  have ht : ∀ᶠ z in 𝓝 x, 0 < t z := by
    have hne' := (hf.2.2.2.2.2.2.2.2.2.1 y hy).trans_ne hne
    exact ((hc y hy).1.continuousAt.eventually_ne hne').mono fun _ hz => entryTime_pos hz u
  have hv' : HasFDerivAt (fun z => log (w y z)) (V y + θ • R) x := by
    rw [show V y + θ • R = V₀ y from sub_add_cancel _ _]
    exact hv y hy
  have hh : HasFDerivAt (fun z => log (σ z)) (H + θ • R) x := by
    have he : H = bandFractionMean s m V₀ y u (r * m y) - θ • R :=
      band_fraction_center hm.self_of_nhds h0 hne u (mul_nonneg hr (hm.self_of_nhds y hy).le)
        V₀ (θ • R)
    rw [he,sub_add_cancel]
    refine (band_fraction_mass hm hv h0 hy hne u hr).congr_of_eventuallyEq ?_
    exact hσ.mono fun _ hz => congrArg log hz
  exact band_fraction_density (hm.mono fun _ h => h y hy) hs ht hv' hh
    (band_fraction_time hx hf hy hne u) hk

end RemovableSingularityLean.Weights
