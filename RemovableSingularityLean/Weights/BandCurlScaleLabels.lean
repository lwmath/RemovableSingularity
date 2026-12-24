/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFieldTransfer
public import RemovableSingularityLean.Weights.BandLabelMass
public import RemovableSingularityLean.Weights.BandRecenter
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Moving labels at every point of the annulus

§7. The value of the field only involves the weights,
not their derivatives. This permits matching the values even at a
nondifferentiable endpoint of the counting segment.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature InnerProductSpace OrderedLine MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

variable {S : Set E3} {x z : E3} {p q n : E3 → E3} {M θ T L : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {s r : Finset ℝ} {a : ℝ → E3 → ℝ} {e : ℝ → ℝ}
  {W : E3 → ℝ} {κ : ℝ → ℝ} {Y₀ : E3 → E3}

theorem band_curl_scale_terms (hf : bandFrame S M δ i z q n r a)
    (hx : 0 < ‖z‖) (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hk : Continuous κ) (hi : Integrable κ) (hs : Function.support κ ⊆ Iic L)
    (hone : ∫ t, κ t = 1) (hθ : 0 < θ) (ht : 0 < T) (hn : ∀ t, 0 ≤ κ t) :
    let b := fun y => a y z
    let m := fun y => bandMass W (q z) (n z) (b y)
    let w := bandLabelAverage r W q n a κ θ T
    let H := bandHeight q a
    let Y := fun y => bandRaise z (bandHeightForm q a z y)
    let ν := gapBaseNormal S z z
    Y₀ z = (∫ u, bandA κ θ r 0 b m T Y u ∂biasMeasure) →
    ‖z‖⁻¹ • svProj ν (Y₀ z) =
      ∑ y ∈ r with y ≠ 0, bandHeightField S (H y) (w y) z := by
  intro b m w H Y ν hY
  have he : ‖z‖ • (∑ y ∈ r with y ≠ 0, bandHeightField S (H y) (w y) z) =
      svProj ν (Y₀ z) := by
    have hav : (∑ y ∈ r with y ≠ 0, w y z • Y y) =
        ∫ u, bandA κ θ r 0 b m T Y u ∂biasMeasure :=
      band_label_sum hf hw hk hi hs hone hθ ht hn Y
    rw [hY,← hav,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
    have h : (‖z‖ / H y z) • bandTangent ν (H y) z = svProj ν (Y y) :=
      (band_height_tangent hf hx hy hne ν).2.2
    rw [map_smul,← h,bandHeightField,smul_smul,smul_smul,← mul_div_assoc,
      ← mul_div_assoc,mul_comm ‖z‖]
  rw [← he,inv_smul_smul₀ hx.ne']

theorem band_curl_scale_labels (hz : z ∈ S) (hx : 0 < ‖z‖) (hT : 0 < T)
    (hp : p z = z) (hp' : DifferentiableAt ℝ p z) (hp₀ : ∀ᶠ u in 𝓝[S] z, p u = u)
    (ha : ∀ y ∈ s, ContDiffAt ℝ 1 (a y) z)
    (hf : bandFrame S M δ i z q (n ∘ q) r (fun c => a (e c) ∘ q))
    (he : e 0 = 0) (hi : StrictMonoOn e r)
    (hs : ∀ b ∈ r, e b ∈ s ∧ a (e b) z = b)
    (hret : ∀ y ∈ s, |a y z| ≤ T → y ∈ r.image e)
    (W : E3 → ℝ) (κ : ℝ → ℝ) (θ : ℝ) :
    let b := fun c => a (e c) ∘ q
    let h := bandHeight p a
    let h' := bandHeight q b
    let w := bandLabelAverage s W p n a κ θ T
    let v := bandLabelAverage r W q (n ∘ q) b κ θ T
    (∑ y ∈ s with y ≠ 0, bandHeightField S (h y) (w y) z) =
      ∑ y ∈ r with y ≠ 0, bandHeightField S (h' y) (v y) z := by
  intro b h h' w v
  obtain ⟨hq,_,hm,hq₀,hd,_,_,hr,_⟩ := show bandFrame S M δ i z q (n ∘ q) r b from hf
  have hw := (band_moment_weights hT hr he hi (fun y hy => (hs y hy).1)
    (fun y hy => (ha y hy).continuousAt) hret hp₀ hq₀ n W κ θ).self_of_nhdsWithin hz
  refine band_moment_reindex hr he hi (fun y hy => (hs y hy).1) _ _ ?_ ?_
  · intro y hy hne
    have hh : DifferentiableAt ℝ (h (e y)) z := by
      have h₁ := ((ha _ (hs y hy).1).differentiableAt one_ne_zero).abs
        ((hs y hy).2.trans_ne hne)
      exact h₁.mul (hp'.norm ℝ (by rw [hp]; exact norm_pos_iff.mp hx))
    have hh' := (band_height_tangent hf hx hy hne (gapBaseNormal S z z)).2.1
    have hg : h (e y) =ᶠ[𝓝[S] z] h' y := by
      filter_upwards [hp₀,hq₀] with u hu hu'
      simp only [h,h',b,bandHeight,Function.comp_apply,hu,hu']
    have ht : bandTangent (gapBaseNormal S z z) (h (e y)) z =
        bandTangent (gapBaseNormal S z z) (h' y) z :=
      band_moment_tangent_germ hq hm hd hh hh' hg
    have hv : w (e y) z = v y z := hw.1 _ hy hne
    rw [bandHeightField,bandHeightField,ht,hv,hg.self_of_nhdsWithin hz]
  intro y hy hne hn
  have hzero : w y z = 0 := hw.2 _ hy hne hn
  rw [bandHeightField,hzero,zero_div,zero_smul]

end RemovableSingularityLean.Weights
