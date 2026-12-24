/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RimArcs
public import RemovableSingularityLean.FiniteGenus.RegularDirections
public import RemovableSingularityLean.FiniteGenus.BoundaryCharts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compact parametrizations of the boundary zeros

§3. Complete the angularly transverse differential of Q to
produce a chart of its zero locus. A small compact neighborhood in
this chart suffices for both the area and Sard estimates.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped RealInnerProductSpace ENNReal NNReal

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Domain" => ℝ × Plane

/-- A compact piece of the normal bundle in direction coordinates
near a regular zero. It covers every nearby solution of Q = 0. -/
theorem compact_boundary_zero_chart {Q : Domain → ℝ} {a : Domain}
    (hc : ContDiffAt ℝ 1 Q a) (hz : Q a = 0)
    (ht : ∃ w, fderiv ℝ Q a (0, w) ≠ 0) {U : Set Domain} (hu : U ∈ 𝓝 a) :
    ∃ (B : Set Plane) (s : Plane → ℝ) (F : Plane → Plane),
      IsCompact B ∧
      (∀ y ∈ B, (s y, F y) ∈ U ∧ ContDiffAt ℝ 1 s y ∧ ContDiffAt ℝ 1 F y ∧
        (∀ᶠ z in 𝓝 y, Q (s z, F z) = 0) ∧ ContDiffAt ℝ 1 Q (s y, F y) ∧
        ∃ w, fderiv ℝ Q (s y, F y) (0, w) ≠ 0) ∧
      ∀ᶠ p in 𝓝 a, Q p = 0 → ∃ y ∈ B, s y = p.1 ∧ F y = p.2 := by
  obtain ⟨w, hw⟩ := ht
  have hs : Function.Surjective (fderiv ℝ Q a) :=
    fun r => ⟨(r / fderiv ℝ Q a (0, w)) • ((0, w) : Domain), by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  obtain ⟨P, hp⟩ := complete_differential (B := Plane) hs Module.finrank_prod
  let H : Domain → Domain := fun p => (Q p, P p)
  let A := (LinearEquiv.ofBijective ((fderiv ℝ Q a).prod P).toLinearMap hp).toContinuousLinearEquiv
  have hH : ContDiffAt ℝ 1 H a := hc.prodMk P.contDiff.contDiffAt
  have hA : HasFDerivAt H (A : Domain →L[ℝ] Domain) a :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt
  have hstrict := hH.hasStrictFDerivAt hA one_ne_zero
  let G := hH.localInverse hA one_ne_zero
  let ψ := fun y : Plane => G (0, y)
  have he : H a = (0, P a) := Prod.ext hz rfl
  have hg : ContDiffAt ℝ 1 G (0, P a) := he ▸ hH.to_localInverse hA one_ne_zero
  have hψ : ContDiffAt ℝ 1 ψ (P a) :=
    hg.comp (P a) (f := Prod.mk 0) (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : ψ (P a) = a := by
    unfold ψ
    rw [← he]
    exact hH.localInverse_apply_image hA one_ne_zero
  have hright : ∀ᶠ z in 𝓝 (0, P a), H (G z) = z := he ▸ hstrict.eventually_right_inverse
  have hzero : ∀ᶠ y in 𝓝 (P a), Q (ψ y) = 0 :=
    ((continuous_const.prodMk continuous_id |>.tendsto (P a)).eventually hright).mono
      fun _ hh => congrArg Prod.fst hh
  have hlim := hψ.continuousAt.tendsto
  rw [h0] at hlim
  have hne : ∀ᶠ p in 𝓝 a, fderiv ℝ Q p (0, w) ≠ 0 :=
    ((hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).eventually_ne hw
  have hall : ∀ᶠ y in 𝓝 (P a), ψ y ∈ U ∧ ContDiffAt ℝ 1 ψ y ∧
      (∀ᶠ z in 𝓝 y, Q (ψ z) = 0) ∧ ContDiffAt ℝ 1 Q (ψ y) ∧
      fderiv ℝ Q (ψ y) (0, w) ≠ 0 :=
    (hlim.eventually hu).and ((hψ.eventually (by norm_num)).and
      ((eventually_eventually_nhds.mpr hzero).and
        (hlim.eventually ((hc.eventually (by norm_num)).and hne))))
  obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨closedBall (P a) r, fun y => (ψ y).1, fun y => (ψ y).2,
    isCompact_closedBall _ _, ?_, ?_⟩
  · intro y hy
    obtain ⟨hu', hc', hq, hd, hn⟩ := hB hy
    exact ⟨hu', hc'.fst, hc'.snd, hq, hd, w, hn⟩
  · filter_upwards [hstrict.eventually_left_inverse,
      P.continuous.continuousAt.eventually (closedBall_mem_nhds (P a) hr)] with p hp' hb hz'
    change G (Q p, P p) = p at hp'
    rw [hz'] at hp'
    exact ⟨P p, hb, congrArg Prod.fst hp', congrArg Prod.snd hp'⟩

/-- For almost every direction all zeros in a neighborhood of the
center are simple. The same compact patch covers their parameter values. -/
theorem local_boundary_zero_estimates (μ : Measure Plane) [Measure.IsAddHaarMeasure μ]
    {Q : Domain → ℝ} {a : Domain} (hc : ContDiffAt ℝ 1 Q a)
    (ht : Q a = 0 → ∃ w, fderiv ℝ Q a (0, w) ≠ 0) :
    ∃ (B : Set Plane) (s : Plane → ℝ) (F : Plane → Plane) (V : Set Domain),
      IsCompact B ∧ (∀ y ∈ B, ContDiffAt ℝ 1 F y) ∧ V ∈ 𝓝 a ∧
      (∀ p ∈ V, Q p = 0 → ∃ y ∈ B, s y = p.1 ∧ F y = p.2) ∧
      ∀ᵐ d ∂μ, ∀ t, (t, d) ∈ V → Q (t, d) = 0 → deriv (fun z => Q (z, d)) t ≠ 0 := by
  by_cases hz : Q a = 0
  · obtain ⟨B, s, F, hb, hh, hv⟩ :=
      compact_boundary_zero_chart hc hz (ht hz) univ_mem
    let V := {p : Domain | Q p = 0 → ∃ y ∈ B, s y = p.1 ∧ F y = p.2}
    refine ⟨B, s, F, V, hb, fun y hy => (hh y hy).2.2.1, hv, fun _ h => h, ?_⟩
    have ha := ae_simple_boundary_zeros (ι := Unit) μ (K := fun _ => B) (s := fun _ => s)
      (F := fun _ => F) (Q := fun _ => Q)
      (fun _ y hy => (hh y hy).2.1.differentiableAt one_ne_zero)
      (fun _ y hy => (hh y hy).2.2.1.differentiableAt one_ne_zero)
      (fun _ y hy => (hh y hy).2.2.2.1)
      (fun _ y hy => ⟨_, ((hh y hy).2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt,
        (hh y hy).2.2.2.2.2⟩)
    filter_upwards [ha] with d hd t ht' hz'
    obtain ⟨y, hy, he, he'⟩ := ht' hz'
    exact (show s y = t from he) ▸ (hd () y hy he').2
  · let V := {p : Domain | Q p ≠ 0}
    refine ⟨∅, 0, 0, V, isCompact_empty, by simp, hc.continuousAt.eventually_ne hz,
      fun _ h h' => (h h').elim, ?_⟩
    exact Eventually.of_forall fun _ _ h h' => (h h').elim

/-- Assemble the finitely many local estimates on a compact target
piece times the outer boundary. The local estimates can overlap. -/
theorem finite_boundary_patches (μ : Measure Plane) [Measure.IsAddHaarMeasure μ]
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {D : Set Plane} {Γ : Set X} (hd : IsCompact D) (hΓ : IsCompact Γ)
    (C : Plane → Set X) (P : Plane → X → Prop)
    (hloc : ∀ a ∈ D ×ˢ Γ,
      ∃ (B : Set Plane) (q : Plane → X) (F : Plane → Plane) (V : Set (Plane × X)),
        IsCompact B ∧ (∀ y ∈ B, ContDiffAt ℝ 1 F y) ∧ V ∈ 𝓝 a ∧
        (∀ p ∈ V ∩ (D ×ˢ Γ), p.2 ∈ C p.1 → p.2 ∈ q '' (B ∩ F ⁻¹' {p.1})) ∧
        (∀ᵐ d ∂μ, ∀ z ∈ Γ, (d, z) ∈ V → z ∈ C d → P d z) ∧
        (a.2 ∉ C a.1 → ∀ p ∈ V ∩ (D ×ˢ Γ), p.2 ∉ C p.1))
    {w : Plane → ℝ≥0∞} (hw : Measurable w) {M : ℝ≥0} (hb : ∀ d, w d ≤ M) :
    let b := fun d => {z ∈ Γ | d ∈ D ∧ z ∈ C d}.ncard
    (∀ᵐ d ∂μ, d ∈ D → (Γ ∩ C d).Finite ∧ ∀ z ∈ Γ ∩ C d, P d z) ∧
      AEMeasurable b μ ∧ (∫⁻ d, (b d : ℝ≥0∞) * w d ∂μ) < ∞ ∧
      Integrable (fun d => (b d : ℝ)) (μ.withDensity w) := by
  intro b
  let T := D ×ˢ Γ
  let A (d : Plane) := {z ∈ Γ | d ∈ D ∧ z ∈ C d}
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hc : IsClosed {p : Plane × X | p.2 ∈ A p.1} := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
    intro p hp
    by_cases h : p ∈ T
    · obtain ⟨_, _, _, V, _, _, hv, _, _, ha⟩ := hloc p h
      have hn : p.2 ∉ C p.1 := fun hh => hp ⟨h.2, h.1, hh⟩
      filter_upwards [hv] with z hz hz'
      exact ha hn z ⟨hz, hz'.2.1, hz'.1⟩ hz'.2.2
    · filter_upwards [(hd.prod hΓ).isClosed.isOpen_compl.mem_nhds h] with z hz hz'
      exact hz ⟨hz'.2.1, hz'.1⟩
  choose B q F V hB hF hV hcov hs _ using hloc
  obtain ⟨I, hI⟩ := (hd.prod hΓ).elim_nhds_subcover' V hV
  let k := fun i : I => B i.val.val i.val.property
  let f := fun i : I => F i.val.val i.val.property
  let g := fun i : I => q i.val.val i.val.property
  have hcover (d : Plane) : A d ⊆ ⋃ i, g i '' (k i ∩ f i ⁻¹' {d}) := by
    intro z hz
    obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hI (show (d, z) ∈ T from ⟨hz.2.1, hz.1⟩))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hcov _ i.property _ ⟨he, hz.2.1, hz.1⟩ hz.2.2⟩
  obtain ⟨hf, hi⟩ := boundary_count_integrable μ (K := k) (Q := f) g A
    (fun i => hB _ i.val.property) (fun i => hF _ i.val.property) (Eventually.of_forall hcover) hb
  have hm : AEMeasurable b μ := aemeasurable_ncard_of_closed_relation hc hf
  have hcast : AEMeasurable (fun d => (b d : ℝ≥0∞)) μ :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp_aemeasurable hm
  refine ⟨?_, hm, hi, ?_⟩
  · have hall := ae_all_iff.mpr (fun i : I => hs _ i.val.property)
    filter_upwards [hf, hall] with d hd' hall' hdD
    refine ⟨hd'.subset (fun z hz => ⟨hz.1, hdD, hz.2⟩), fun z hz => ?_⟩
    obtain ⟨i, hi', he⟩ := mem_iUnion₂.mp (hI (show (d, z) ∈ T from ⟨hdD, hz.1⟩))
    exact hall' ⟨i, hi'⟩ z hz.1 he hz.2
  · have hi' : (∫⁻ y, (b y : ℝ≥0∞) ∂μ.withDensity w) < ∞ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hcast]
      simpa only [Pi.mul_apply, mul_comm, b, A] using hi
    simpa using
      integrable_toReal_of_lintegral_ne_top
        (hcast.mono_ac (withDensity_absolutelyContinuous _ _)) hi'.ne

end RemovableSingularityLean.FiniteGenus
