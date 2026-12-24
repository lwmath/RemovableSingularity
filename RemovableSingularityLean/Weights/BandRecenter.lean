/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRelabel
public import RemovableSingularityLean.Weights.BandPatch
public import RemovableSingularityLean.Weights.BandEndpointPull
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Centering a regular surface frame at a point of a fixed patch

Use the new tangent projection and the old normal and height
functions. The list is restricted to the hits still inside the
counting segment at the new center.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

/-- Keep the identification of every retained label. Labels outside
the image lie strictly beyond the cap at the new center. -/
theorem band_recenter_frame (hs : embedded_surface S) (hz : z ∈ countDomain S M δ (i+1))
    (hf : bandPatch S (bandLength (δ (i+1)*M)) z n s a)
    (hdom : ∀ n : E3, n = gapBaseNormal S z z ∨ n = -gapBaseNormal S z z →
      ∀ t ∈ bandAtoms S z n (bandLength (δ (i+1)*M)), bandPoint z n t ∈ countDomain S M δ i) :
    ∃ (q : E3 → E3) (r : Finset ℝ) (e : ℝ → ℝ),
      bandFrame S M δ i z q (n ∘ q) r (fun c => a (e c) ∘ q) ∧
      (bandEndpointWithin S s a (bandLength (δ (i+1)*M)) z →
        ∀ y ∈ r, y ≠ 0 → bandLabelRegular r (fun c => a (e c) ∘ q)
        (bandLength (δ (i+1)*M)) y z) ∧
      e 0 = 0 ∧ StrictMonoOn e r ∧ (∀ b ∈ r, e b ∈ s ∧ a (e b) z = b) ∧
      ∀ y ∈ s, |a y z| ≤ bandLength (δ (i+1)*M) → y ∈ r.image e := by
  let T := bandLength (δ (i+1)*M)
  obtain ⟨hn,h0,ho,ha,hv⟩ := hf
  have hzs := hz.1.1
  have hz' : 0 < ‖z‖ := hz.1.2.1
  obtain ⟨q,hq,hc,hm,hi,hdq⟩ := band_retract hs hzs hz'
  have ht : Tendsto q (𝓝 z) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hq] using hc.continuousAt.tendsto,hm⟩
  have hv' := ht.eventually hv
  have hbase := hv'.self_of_nhds
  rw [hq] at hbase
  obtain ⟨r,e,hr,he,he',ho',hcut,hcov⟩ := band_relabel h0 (show 0 < T from exp_pos _)
    hbase.2.1 ho (fun c h => (ha c h).continuousAt)
  have hc' := hc.differentiableAt one_ne_zero
  have hb : ∀ᶠ u in 𝓝 z, ∀ t, t ∈ bandAtoms S (q u) (n (q u)) T ↔
      t ∈ r.image (fun b => a (e b) (q u)) ∧ |t| ≤ T := by
    filter_upwards [hv', (ht.mono_right nhdsWithin_le_nhds).eventually hcov] with u hu hu'
    intro t
    rw [hu.2.2.2]
    exact and_congr_left (hu' t)
  have hb' := hb.self_of_nhds
  rw [hq] at hb'
  have hr' (t) : t ∈ r ↔ t ∈ bandAtoms S z (n z) T := by
    rw [hb']
    constructor
    · intro h
      have hh := he' t h
      exact ⟨Finset.mem_image.mpr ⟨t,h,hh.2⟩,hcut t h⟩
    · rintro ⟨h,_⟩
      obtain ⟨b,hb₀,rfl⟩ := Finset.mem_image.mp h
      rwa [(he' _ hb₀).2]
  have hn' : ContDiffAt ℝ 1 (n ∘ q) z := (show ContDiffAt ℝ 1 n (q z) by rwa [hq]).comp z hc
  have hret (y) (hy : y ∈ s) (hcut' : |a y z| ≤ T) : y ∈ r.image e := by
    have hu := (hcov.self_of_nhds (a y z) hcut').mp (Finset.mem_image_of_mem _ hy)
    obtain ⟨c,hc₀,he₀⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨c,hc₀,ho.injOn (he' c hc₀).1 hy he₀⟩
  refine ⟨q,r,e,?_,fun hd => band_endpoint_pull hd hr he (fun c h => (he' c h).1)
    ho' hq hc' hm,he,ho',he',hret⟩
  refine ⟨hq,hc,hm,hi,hdq,hn',hv'.mono (fun _ h => h.1),hr,?_,?_,?_,?_,hb⟩
  · simpa only [Function.comp_apply,hq] using hr'
  · intro c h
    simpa only [Function.comp_apply,hq] using (he' c h).2
  · exact hv'.mono fun _ h => by simpa only [Function.comp_apply,he] using h.2.1
  · intro c h
    have hc₀ := (he' c h).1
    have h₁ : ContDiffAt ℝ 1 (a (e c) ∘ q) z :=
      (show ContDiffAt ℝ 1 (a (e c)) (q z) by rw [hq]; exact ha _ hc₀).comp z hc
    have h₂ := hc.norm ℝ (show q z ≠ 0 by rw [hq]; exact norm_pos_iff.mp hz')
    refine ⟨h₁,hc.add ((h₁.mul h₂).smul hn'),hv'.mono (fun _ H => H.2.2.1 _ hc₀),?_⟩
    have hs' : n z = gapBaseNormal S z z ∨ n z = -gapBaseNormal S z z := by
      rcases hbase.1 with h|h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,neg_neg])
    simp only [bandHit,Function.comp_apply,hq,(he' _ h).2]
    exact hdom _ hs' c ((hr' c).mp h)

theorem band_recenter_data (hs : embedded_surface S) (hz : z ∈ countDomain S M δ (i+1))
    (hf : bandPatch S (bandLength (δ (i+1)*M)) z n s a)
    (hd : bandEndpointWithin S s a (bandLength (δ (i+1)*M)) z)
    (hdom : ∀ n : E3, n = gapBaseNormal S z z ∨ n = -gapBaseNormal S z z →
      ∀ t ∈ bandAtoms S z n (bandLength (δ (i+1)*M)), bandPoint z n t ∈ countDomain S M δ i) :
    ∃ (q : E3 → E3) (r : Finset ℝ) (e : ℝ → ℝ),
      bandFrame S M δ i z q (n ∘ q) r (fun c => a (e c) ∘ q) ∧
      (∀ y ∈ r, y ≠ 0 → bandLabelRegular r (fun c => a (e c) ∘ q)
        (bandLength (δ (i+1)*M)) y z) ∧
      e 0 = 0 ∧ StrictMonoOn e r ∧ (∀ b ∈ r, e b ∈ s ∧ a (e b) z = b) ∧
      ∀ y ∈ s, |a y z| ≤ bandLength (δ (i+1)*M) → y ∈ r.image e := by
  obtain ⟨q,r,e,hf',hr,he⟩ := band_recenter_frame hs hz hf hdom
  exact ⟨q,r,e,hf',hr hd,he⟩

theorem band_recenter (hs : embedded_surface S) (hz : z ∈ countDomain S M δ (i+1))
    (hf : bandPatch S (bandLength (δ (i+1)*M)) z n s a)
    (hd : bandEndpointWithin S s a (bandLength (δ (i+1)*M)) z)
    (hdom : ∀ n : E3, n = gapBaseNormal S z z ∨ n = -gapBaseNormal S z z →
      ∀ t ∈ bandAtoms S z n (bandLength (δ (i+1)*M)), bandPoint z n t ∈ countDomain S M δ i) :
    ∃ p n s a, bandFrame S M δ i z p n s a ∧
      ∀ y ∈ s, y ≠ 0 → bandLabelRegular s a (bandLength (δ (i+1)*M)) y z := by
  obtain ⟨q,r,e,hf',hr,_⟩ := band_recenter_data hs hz hf hd hdom
  exact ⟨q,n ∘ q,r,fun c => a (e c) ∘ q,hf',hr⟩

end RemovableSingularityLean.Weights
