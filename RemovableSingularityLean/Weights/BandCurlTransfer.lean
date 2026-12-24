/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOrientation
public import RemovableSingularityLean.Weights.BandMomentFieldTransfer
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relabeling the actual weak curl

§7. Equality on the surface identifies the tangent derivative
of the Lipschitz coefficient after retraction. The labels left outside
the count segment have zero coefficient and zero tangent derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature
open scoped Topology RealInnerProductSpace ContDiff

variable {S : Set E3} {z : E3} {p q n : E3 → E3} {M θ T : ℝ} {δ : ℕ → ℝ} {i : ℕ}
  {F : E3 → E3 → ℝ} {s r : Finset ℝ} {a : ℝ → E3 → ℝ} {e : ℝ → ℝ}
  {W : E3 → ℝ} {κ : ℝ → ℝ}

private theorem band_curl_germ {h h' w v : E3 → ℝ} (hz : z ∈ S)
    (hp : p z = z) (hp' : DifferentiableAt ℝ p z)
    (hpS : ∀ᶠ u in 𝓝 z, p u ∈ S) (hp₀ : ∀ᶠ u in 𝓝[S] z, p u = u)
    (hq : q z = z) (hm : ∀ᶠ u in 𝓝 z, q u ∈ S)
    (hd : HasFDerivAt q (svProj (gapBaseNormal S z z)) z)
    (hh : DifferentiableAt ℝ h z) (hh' : DifferentiableAt ℝ h' z)
    (he : h =ᶠ[𝓝[S] z] h') (hp₁ : 0 < h' z)
    (hv : DifferentiableAt ℝ v z) (hw : w =ᶠ[𝓝[S] z] v)
    (n : E3 → E3) :
    bandHeightField S h w z = bandHeightField S h' v z ∧
    bandCurlDensity S n h (w ∘ p) z = bandCurlDensity S n h' v z := by
  have ht : Tendsto p (𝓝 z) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hp] using hp'.continuousAt.tendsto,hpS⟩
  have hw' : w ∘ p =ᶠ[𝓝 z] v ∘ p := ht.eventually hw
  have hwD : DifferentiableAt ℝ (w ∘ p) z :=
    ((show DifferentiableAt ℝ v (p z) by rwa [hp]).comp z hp').congr_of_eventuallyEq hw'
  have hw₀ : w ∘ p =ᶠ[𝓝[S] z] v := by
    filter_upwards [hp₀,hw] with u hu he'
    rwa [Function.comp_apply,hu]
  have hp₂ := (he.eq_of_nhdsWithin hz).trans_ne hp₁.ne'
  have hg₁ := hh.log hp₂
  have hg₂ := hh'.log hp₁.ne'
  have he' : (fun x => Real.log (h x)) =ᶠ[𝓝[S] z] fun x => Real.log (h' x) :=
    he.mono fun _ h => congrArg Real.log h
  have h₁ := band_moment_tangent_germ hq hm hd hg₁ hg₂ he'
  have h₂ := band_moment_tangent_germ hq hm hd hwD hv hw₀
  rw [band_curl_height S hh ((he.eq_of_nhdsWithin hz).symm ▸ hp₁),
    band_curl_height S hh' hp₁,hw.eq_of_nhdsWithin hz,bandCurlDensity,bandCurlDensity,h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem band_curl_transfer (hz : z ∈ S) (hx : 0 < ‖z‖) (hT : 0 < T)
    (hp : p z = z) (hp' : DifferentiableAt ℝ p z)
    (hpS : ∀ᶠ u in 𝓝 z, p u ∈ S) (hp₀ : ∀ᶠ u in 𝓝[S] z, p u = u)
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
    (∀ y ∈ r, y ≠ 0 → DifferentiableAt ℝ (v y) z) →
    (∑ y ∈ s with y ≠ 0, bandHeightField S (h y) (w y) z) =
      (∑ y ∈ r with y ≠ 0, bandHeightField S (h' y) (v y) z) ∧
    (∑ y ∈ s with y ≠ 0, bandCurlDensity S n (h y) (w y ∘ p) z) =
      (∑ y ∈ r with y ≠ 0, bandCurlDensity S n (h' y) (v y) z) := by
  intro b h h' w v hv
  have hf' := hf
  obtain ⟨hq,_,hm,hq₀,hd,_,_,hr,_⟩ := hf'
  have hw := band_moment_weights hT hr he hi (fun y hy => (hs y hy).1)
    (fun y hy => (ha y hy).continuousAt) hret hp₀ hq₀ n W κ θ
  have hmatch (y) (hy : y ∈ r) (hne : y ≠ 0) :
      bandHeightField S (h (e y)) (w (e y)) z = bandHeightField S (h' y) (v y) z ∧
      bandCurlDensity S n (h (e y)) (w (e y) ∘ p) z =
        bandCurlDensity S n (h' y) (v y) z := by
    have hh : DifferentiableAt ℝ (h (e y)) z := by
      have h₁ := ((ha _ (hs y hy).1).differentiableAt one_ne_zero).abs
        ((hs y hy).2.trans_ne hne)
      exact h₁.mul (hp'.norm ℝ (by rw [hp]; exact norm_pos_iff.mp hx))
    have hh' := (band_height_tangent hf hx hy hne (n z)).2.1
    have hg : h (e y) =ᶠ[𝓝[S] z] h' y := by
      filter_upwards [hp₀,hq₀] with u hu hu'
      simp only [h,h',b,bandHeight,Function.comp_apply,hu,hu']
    exact band_curl_germ hz hp hp' hpS hp₀ hq hm hd hh hh' hg
      (band_height_tangent hf hx hy hne (n z)).1 (hv y hy hne)
      (hw.mono fun _ H => H.1 _ hy hne) n
  have hzero (y) (hy : y ∈ s) (hne : y ≠ 0) (hny : y ∉ r.image e) :
      bandHeightField S (h y) (w y) z = 0 ∧ bandCurlDensity S n (h y) (w y ∘ p) z = 0 := by
    have ht : Tendsto p (𝓝 z) (𝓝[S] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hp] using hp'.continuousAt.tendsto,hpS⟩
    have he' : w y ∘ p =ᶠ[𝓝 z] fun _ => 0 :=
      ht.eventually (hw.mono fun _ H => H.2 _ hy hne hny)
    have hd' : fderiv ℝ (w y ∘ p) z = 0 := by rw [he'.fderiv_eq,fderiv_const_apply]
    have hw' : w y z = 0 := by simpa only [Function.comp_apply,hp] using he'.self_of_nhds
    simp [bandHeightField,bandCurlDensity,bandTangent,hd',hw']
  constructor
  · exact band_moment_reindex hr he hi (fun y hy => (hs y hy).1) _ _
      (fun y hy hne => (hmatch y hy hne).1)
      (fun y hy hne hny => (hzero y hy hne hny).1)
  exact band_moment_reindex hr he hi (fun y hy => (hs y hy).1) _ _
    (fun y hy hne => (hmatch y hy hne).2)
    (fun y hy hne hny => (hzero y hy hne hny).2)

end RemovableSingularityLean.Weights
