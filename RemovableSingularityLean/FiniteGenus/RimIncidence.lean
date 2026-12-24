/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.BoundaryZeros
public import RemovableSingularityLean.FiniteGenus.DirectionCover
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Boundary critical points in a direction chart

§3. Build the angularly transverse equation on each boundary
arc. Compactness then gives the integrated count and almost everywhere
simplicity on the actual outer boundary of the window.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped RealInnerProductSpace ENNReal NNReal

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Domain" => ℝ × Plane

variable {S : Set E3} {R ρ : ℝ} {D : Set Plane} {u : E3 × Plane → ℝ}
  {γ : ℝ → E3} {t : ℝ} {d : Plane}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "K" => (insert (0 : E3) W : Set E3)
local notation "Γ" => outer_rim S 0 R
local notation "B" => (fun b : Plane => rim_critical S 0 R (fun y => u (y, b)))

/-- The boundary equation Q in arbitrary regular arc coordinates. -/
@[expose] noncomputable def rimEquation (u : E3 × Plane → ℝ) (γ : ℝ → E3)
    (q : Domain) : ℝ := ⟪diskNormal u (γ q.1, q.2), deriv γ q.1⟫

/-- Only simple zeros of the tangential component of the normalized
gradient occur in the generic boundary count. -/
@[expose] def simple_rim_zero (S : Set E3) (R : ℝ) (u : E3 × Plane → ℝ)
    (d : Plane) (x : E3) : Prop :=
  ∃ (γ : ℝ → E3) (t : ℝ), γ t = x ∧ ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧
    (∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R) ∧
    rimEquation u γ (t, d) = 0 ∧ deriv (fun s => rimEquation u γ (s, d)) t ≠ 0

theorem rim_equation_transverse (hc : ContDiffAt ℝ 2 γ t) (hv : deriv γ t ≠ 0)
    (hN : ContDiffAt ℝ 1 (diskNormal u) (γ t, d))
    (h1 : ∀ᶠ q in 𝓝 (γ t, d), ‖diskNormal u q‖ = 1)
    (hi : Function.Injective (fun w => fderiv ℝ (diskNormal u) (γ t, d) (0, w))) :
    ContDiffAt ℝ 1 (rimEquation u γ) (t, d) ∧
      (rimEquation u γ (t, d) = 0 → ∃ w, fderiv ℝ (rimEquation u γ) (t, d) (0, w) ≠ 0) := by
  let j := fun q : Domain => (γ q.1, q.2)
  have hj : ContDiffAt ℝ 1 j (t, d) :=
    ((hc.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp (t, d) (f := Prod.fst)
      contDiffAt_fst).prodMk contDiffAt_snd
  have hn := hN.comp (t, d) hj
  have ht : ContDiffAt ℝ 1 (deriv γ) t := hc.derivWithin (by norm_num)
  refine ⟨hn.inner ℝ (ht.comp (t, d) (f := Prod.fst) contDiffAt_fst), fun hz => ?_⟩
  have he := (hN.differentiableAt one_ne_zero).hasFDerivAt.comp (t, d)
    (((hc.differentiableAt (by norm_num)).hasFDerivAt.comp (t, d)
      (f := Prod.fst) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hinj : Function.Injective (fun w => fderiv ℝ (diskNormal u ∘ j) (t, d) (0, w)) := by
    have hh : fderiv ℝ (diskNormal u ∘ j) (t, d) = _ := he.fderiv
    rw [hh]
    change Function.Injective (fun w => fderiv ℝ (diskNormal u) (γ t, d)
      (fderiv ℝ γ t 0, w))
    rw [map_zero]
    exact hi
  obtain ⟨D, hD, w, hw⟩ := boundary_sard_derivative (by simp [E3])
    (hn.differentiableAt one_ne_zero) (hj.continuousAt.eventually h1) hinj
    (ht.differentiableAt one_ne_zero) hv hz
  exact ⟨w, by rw [show fderiv ℝ (rimEquation u γ) (t, d) = D from hD.fderiv]; exact hw⟩

variable (μ : Measure Plane) [Measure.IsAddHaarMeasure μ]

private theorem local_rim_incidence (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S 0 R)
    (hu : ∀ d ∈ D, ∀ x ∈ W, DifferentiableAt ℝ u (x, d))
    (hN : ∀ d ∈ D, ∀ x ∈ W, ContDiffAt ℝ 1 (diskNormal u) (x, d))
    (h1 : ∀ d ∈ D, ∀ x ∈ W, ∀ᶠ q in 𝓝 (x, d), ‖diskNormal u q‖ = 1)
    (hi : ∀ d ∈ D, ∀ x ∈ W,
      Function.Injective (fun w => fderiv ℝ (diskNormal u) (x, d) (0, w)))
    (a : Plane × K) (ha : a ∈ D ×ˢ Γ) :
    ∃ (L : Set Plane) (q : Plane → K) (F : Plane → Plane) (V : Set (Plane × K)),
      IsCompact L ∧ (∀ y ∈ L, ContDiffAt ℝ 1 F y) ∧ V ∈ 𝓝 a ∧
      (∀ p ∈ V ∩ (D ×ˢ Γ), p.2 ∈ B p.1 → p.2 ∈ q '' (L ∩ F ⁻¹' {p.1})) ∧
      (∀ᵐ d ∂μ, ∀ z ∈ Γ, (d, z) ∈ V → z ∈ B d → d ∈ D → simple_rim_zero S R u d z.val) ∧
      (a.2 ∉ B a.1 → ∀ p ∈ V ∩ (D ×ˢ Γ), p.2 ∉ B p.1) := by
  classical
  have hw (z : K) (hz : z ∈ Γ) : z.val ∈ W := by
    refine (mem_insert_iff.mp z.property).resolve_left ?_
    intro h
    change dist z.val 0 = R at hz
    rw [h, dist_self] at hz
    exact hR.ne hz
  have hx := hw a.2 ha.2
  obtain ⟨γ, P, h0, hc, hm, hcov⟩ := exists_rim_arc hs hR hr hx.1 ha.2
  let τ := fun z : K => P (z.val - a.2.val)
  let j := fun y : Plane × K => (τ y.2, y.1)
  have he : τ a.2 = 0 := by simp [τ]
  have hj : Continuous j :=
    ((P.continuous.comp (continuous_subtype_val.sub continuous_const)).comp
      continuous_snd).prodMk continuous_fst
  have hτ : Tendsto (fun p : Plane × K => τ p.2) (𝓝 a) (𝓝 0) := by
    rw [← he]
    exact (continuous_fst.comp hj).tendsto a
  have htau : ∀ᶠ p in 𝓝 a, ContDiffAt ℝ 2 γ (τ p.2) ∧ deriv γ (τ p.2) ≠ 0 ∧
      (∀ᶠ s in 𝓝 (τ p.2), γ s ∈ S ∧ dist (γ s) 0 = R) ∧
      (p.2 ∈ Γ → p.2.val = γ (τ p.2)) := by
    filter_upwards [hτ.eventually (hc.eventually (by norm_num)),
      hτ.eventually (eventually_eventually_nhds.mpr hm),
      ((continuous_subtype_val.comp continuous_snd).tendsto a).eventually hcov] with y hy hy' hy''
    exact ⟨hy, rim_arc_regular (hy.differentiableAt (by norm_num)) (hy'.mono fun _ h => h.2.2),
      hy'.mono (fun _ h => ⟨h.1, h.2.1⟩),
      fun hz => (hy'' (hw y.2 hz).1 hz).symm⟩
  have heq (p : Plane × K) (hp : p ∈ D ×ˢ Γ)
      (h : ContDiffAt ℝ 2 γ (τ p.2) ∧ deriv γ (τ p.2) ≠ 0 ∧
        (∀ᶠ s in 𝓝 (τ p.2), γ s ∈ S ∧ dist (γ s) 0 = R) ∧
        (p.2 ∈ Γ → p.2.val = γ (τ p.2))) :
      p.2 ∈ B p.1 ↔ rimEquation u γ (j p) = 0 := by
    have hz := h.2.2.2 hp.2
    have hmem : γ (τ p.2) ∈ W := hz ▸ hw p.2 hp.2
    apply rim_critical_iff_conormal hs hR hr (h.1.differentiableAt (by norm_num))
      h.2.1 h.2.2.1 hz
    · exact (hu _ hp.1 _ hmem).comp _ (f := fun x => (x, p.1))
        (differentiableAt_id.prodMk (differentiableAt_const p.1))
    · intro hzero
      have hh := (h1 _ hp.1 _ hmem).self_of_nhds
      change ‖normalize (gradient (fun y => u (y, p.1)) (γ (τ p.2)))‖ = 1 at hh
      rw [hzero, NormedSpace.normalize, smul_zero, norm_zero] at hh
      exact zero_ne_one hh
  have ha0 := htau.self_of_nhds
  have ha' : γ (τ a.2) ∈ W := (ha0.2.2.2 ha.2) ▸ hx
  obtain ⟨hQ, htrans⟩ := rim_equation_transverse ha0.1 ha0.2.1
    (hN _ ha.1 _ ha') (h1 _ ha.1 _ ha') (hi _ ha.1 _ ha')
  obtain ⟨L, s, F, V, hL, hF, hV, hcover, haes⟩ :=
    local_boundary_zero_estimates μ hQ htrans
  have hv : V ∈ 𝓝 (j a) := hV
  have havoid : ∀ᶠ p in 𝓝 a, a.2 ∉ B a.1 → rimEquation u γ (j p) ≠ 0 := by
    by_cases hz : a.2 ∈ B a.1
    · exact Eventually.of_forall fun _ hn => (hn hz).elim
    have hn : rimEquation u γ (j a) ≠ 0 := mt (heq a ha ha0).mpr hz
    exact ((hj.tendsto a).eventually (hQ.continuousAt.eventually_ne hn)).mono fun _ h _ => h
  obtain ⟨A, hA, hall⟩ :=
    eventually_iff_exists_mem.mp (htau.and (((hj.tendsto a).eventually hv).and havoid))
  let q := fun y => if hy : γ (s y) ∈ K then (⟨γ (s y), hy⟩ : K) else a.2
  refine ⟨L, q, F, A, hL, hF, hA, ?_, ?_, ?_⟩
  · intro p hp hz
    obtain ⟨hh, hv', _⟩ := hall p hp.1
    obtain ⟨y, hy, hsy, hfy⟩ := hcover _ hv' ((heq p hp.2 hh).mp hz)
    have hγ : γ (s y) = p.2.val := (congrArg γ hsy).trans (hh.2.2.2 hp.2.2).symm
    have hmem : γ (s y) ∈ K := hγ.symm ▸ p.2.property
    refine ⟨y, ⟨hy, hfy⟩, ?_⟩
    rw [show q y = (⟨γ (s y), hmem⟩ : K) by simp only [q, dite_eq_left hmem]]
    exact Subtype.ext hγ
  · filter_upwards [haes] with d hd z hz hv' hb hd'
    obtain ⟨hh, hv'', _⟩ := hall (d, z) hv'
    have hzero := (heq (d, z) ⟨hd', hz⟩ hh).mp hb
    exact ⟨γ, τ z, (hh.2.2.2 hz).symm, hh.1, hh.2.1, hh.2.2.1, hzero,
      hd _ hv'' hzero⟩
  · intro hn p hp hb
    obtain ⟨hh, _, hne⟩ := hall p hp.1
    exact hne hn ((heq p hp.2 hh).mp hb)

/-- The finite simple count and the weighted integral bound on a compact
direction patch. The cardinality is that of actual points of Γ, with
zero extension outside D. -/
theorem rim_count_on_direction_patch (hs : embedded_surface S)
    (hp : proper_in S (ball 0 ρ \ {0})) (hρ : R < ρ) (hR : 0 < R)
    (hr : regular_radius S 0 R) (hD : IsCompact D)
    (hu : ∀ d ∈ D, ∀ x ∈ W, DifferentiableAt ℝ u (x, d))
    (hN : ∀ d ∈ D, ∀ x ∈ W, ContDiffAt ℝ 1 (diskNormal u) (x, d))
    (h1 : ∀ d ∈ D, ∀ x ∈ W, ∀ᶠ q in 𝓝 (x, d), ‖diskNormal u q‖ = 1)
    (hi : ∀ d ∈ D, ∀ x ∈ W,
      Function.Injective (fun w => fderiv ℝ (diskNormal u) (x, d) (0, w)))
    {w : Plane → ℝ≥0∞} (hw : Measurable w) {M : ℝ≥0} (hb : ∀ d, w d ≤ M) :
    let b := fun d => {z ∈ B d | d ∈ D}.ncard
    (∀ᵐ d ∂μ, d ∈ D → (B d).Finite ∧ ∀ z ∈ B d, simple_rim_zero S R u d z.val) ∧
      AEMeasurable b μ ∧ (∫⁻ d, (b d : ℝ≥0∞) * w d ∂μ) < ∞ ∧
      Integrable (fun d => (b d : ℝ)) (μ.withDensity w) := by
  intro b
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_filled_window hp hρ)
  have hΓ : IsClosed Γ :=
    isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const
  have he (d : Plane) : {z ∈ Γ | d ∈ D ∧ z ∈ B d} = {z ∈ B d | d ∈ D} := by
    ext z
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1⟩⟩
  obtain ⟨ha, ha'⟩ := finite_boundary_patches μ hD hΓ.isCompact B
    (fun d z => d ∈ D → simple_rim_zero S R u d z.val)
    (local_rim_incidence μ hs hR hr hu hN h1 hi) hw hb
  refine ⟨?_, ?_⟩
  · filter_upwards [ha] with d hd hmem
    obtain ⟨hf, hh⟩ := hd hmem
    exact ⟨hf.subset (fun _ hz => ⟨hz.1, hz⟩), fun z hz => hh z ⟨hz.1, hz⟩ hmem⟩
  · simpa only [he, b] using ha'

end RemovableSingularityLean.FiniteGenus
