/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Surfaces and compactly supported variations

§1 and §2. Use local regular zero sets, including for
the deformed surface which need only be C¹. Choose a normal at one point
at a time. Specify the energy through an integrable density.
-/

@[expose] public section

open Bundle Set Filter MeasureTheory
open scoped Bundle ContDiff Manifold Topology

namespace RemovableSingularityLean

/-- Properness for an embedded subset, expressed as relative closedness. -/
def proper_in {N : Type*} [TopologicalSpace N] (S U : Set N) : Prop :=
  S ⊆ U ∧ closure S ∩ U ⊆ S

/-- The extension in the introduction and the one used in white agree inside U.
No statement about closure points on the outer boundary is needed. -/
theorem closure_inter_eq_insert {N : Type*} [TopologicalSpace N] {S U : Set N} {p : N}
    (h : proper_in S (U \ {p})) (hp : p ∈ U) (ha : p ∈ closure S) :
    closure S ∩ U = insert p S := by
  ext x
  constructor
  · rintro ⟨hx, hu⟩
    by_cases he : x = p
    · exact Or.inl he
    · exact Or.inr (h.2 ⟨hx, hu, he⟩)
  · rintro (rfl | hx)
    · exact ⟨ha, hp⟩
    · exact ⟨subset_closure hx, (h.1 hx).1⟩

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E N]

/-- A local defining function with nonvanishing differential. -/
def defines_surface_at (k : ℕ) (f : N → ℝ) (S : Set N) (x : N) : Prop :=
  ContMDiffAt I₃ 𝓘(ℝ, ℝ) k f x ∧ mfderiv I₃ 𝓘(ℝ, ℝ) f x ≠ 0 ∧
  ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0

/-- An embedded C² surface without boundary. This imposes no connectedness. -/
def embedded_surface (S : Set N) : Prop :=
  ∀ x ∈ S, ∃ f : N → ℝ, defines_surface_at 2 f S x

/-- The surface property is local, so it passes to open restrictions. -/
theorem embedded_surface.inter_open {S V : Set N} (h : embedded_surface S)
    (hv : IsOpen V) : embedded_surface (S ∩ V) := by
  rintro x ⟨hx, hV⟩
  obtain ⟨f, hf, hd, he⟩ := h x hx
  refine ⟨f, hf, hd, ?_⟩
  filter_upwards [he, hv.mem_nhds hV] with y hy hyv
  exact ⟨fun hys => hy.mp hys.1, fun hfy => ⟨hy.mpr hfy, hyv⟩⟩

variable [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]

/-- Pointwise evaluation of the even extension on a normal to the tangent plane. -/
def surface_density (G : (x : N) → TangentSpace I₃ x → ℝ) (S : Set N)
    (x : N) (a : ℝ) : Prop :=
  x ∈ S ∧ ∃ (f : N → ℝ) (ν : TangentSpace I₃ x), defines_surface_at 1 f S x ∧ ‖ν‖ = 1 ∧
    (∀ v : TangentSpace I₃ x, mfderiv I₃ 𝓘(ℝ, ℝ) f x v = 0 → inner ℝ ν v = 0) ∧
    a = G x ν

/-- Two-dimensional Hausdorff measure with the area normalization.
Mathlib uses diameter squared as its covering cost. -/
noncomputable def surfaceMeasure (N : Type*) [EMetricSpace N] [MeasurableSpace N]
    [BorelSpace N] : Measure N :=
  ENNReal.ofReal (Real.pi / 4) • μH[2]

/-- Local energy in Hausdorff measure for the ambient Riemannian distance. -/
def has_energy (G : (x : N) → TangentSpace I₃ x → ℝ) (S W : Set N) (a : ℝ) : Prop :=
  MeasurableSet (S ∩ W) ∧ ∃ d : N → ℝ, IntegrableOn d (S ∩ W) (surfaceMeasure N) ∧
    (∀ x ∈ S ∩ W, surface_density G S x (d x)) ∧ a = ∫ x in S ∩ W, d x ∂(surfaceMeasure N)

/-- Test the energy germ for each C¹ ambient vector field of compact support
and every relatively compact open localization around that support.
Integral curves are required on one time interval for the entire surface. -/
def variation_test (G : (x : N) → TangentSpace I₃ x → ℝ) (S V : Set N)
    (test : (ℝ → ℝ) → Prop) : Prop :=
  ∀ X : (x : N) → TangentSpace I₃ x,
    ContMDiff I₃ (I₃).tangent 1 (fun x => Bundle.TotalSpace.mk' E x (X x)) →
    ∀ W : Set N, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      closure {x | X x ≠ 0} ⊆ W →
      ∃ (ε : ℝ) (Φ : ℝ → N → N) (e : ℝ → ℝ), 0 < ε ∧ Φ 0 = id ∧
        (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) ∧
        (∀ t ∈ Ioo (-ε) ε, has_energy G (Φ t '' S) W (e t)) ∧ test e

/-- The first variation vanishes. -/
def stationary (G : (x : N) → TangentSpace I₃ x → ℝ) (S V : Set N) : Prop :=
  variation_test G S V (fun e => HasDerivAt e 0 0)

/-- The second variation exists and is nonnegative. Use an actual derivative
on a neighborhood of zero to exclude the undefined-derivative convention. -/
def stable (G : (x : N) → TangentSpace I₃ x → ℝ) (S V : Set N) : Prop :=
  variation_test G S V (fun e => ∃ (d : ℝ → ℝ) (a : ℝ), 0 ≤ a ∧
    (∀ᶠ t in 𝓝 0, HasDerivAt e (d t) t) ∧ HasDerivAt d a 0)

/-- Stability in a common punctured neighborhood restricts to smaller open sets. -/
theorem stable.mono {G : (x : N) → TangentSpace I₃ x → ℝ} {S V U : Set N}
    (h : stable G S U) (hv : V ⊆ U) : stable G S V :=
  fun X hX W ho hc hw hs => h X hX W ho hc (hw.trans hv) hs

variable {G : (x : N) → TangentSpace I₃ x → ℝ} {S V W : Set N} {p : N}

omit [IsManifold I₃ ∞ N] in
/-- Adding a point outside the energy window preserves the measured energy.
Even for a nonclosed surface we have the same local equations throughout W. -/
theorem has_energy.insert_of_notMem {a : ℝ} (h : has_energy G S W a)
    (hp : p ∉ W) : has_energy G (insert p S) W a := by
  have he : insert p S ∩ W = S ∩ W := by
    ext x
    constructor
    · rintro ⟨rfl | hx, hw⟩
      · exact (hp hw).elim
      · exact ⟨hx, hw⟩
    · exact fun hx => ⟨Or.inr hx.1, hx.2⟩
  obtain ⟨hm, d, hi, hd, ha⟩ := h
  unfold has_energy
  rw [he]
  refine ⟨hm, d, hi, ?_, ha⟩
  intro x hx
  obtain ⟨hs, f, ν, ⟨hf, hder, hloc⟩, hn, ho, hdv⟩ := hd x hx
  refine ⟨Or.inr hs, f, ν, ⟨hf, hder, ?_⟩, hn, ho, hdv⟩
  have hxp : x ≠ p := fun hxp => hp (hxp ▸ hx.2)
  filter_upwards [hloc, isOpen_compl_singleton.mem_nhds hxp] with y hy hyp
  exact ⟨fun hys => hy.mp (Or.resolve_left hys hyp), fun hfy => Or.inr (hy.mpr hfy)⟩

/-- Part of the all-open-sets conclusion of main. If p is outside V,
the same energy germ works for the extended surface. The case p ∈ V
still needs the logarithmic cutoff of §3. -/
theorem stable.insert_of_notMem (h : stable G S (V \ {p})) (hs : p ∉ S)
    (hp : p ∉ V) : stable G (insert p S) V := by
  classical
  intro X hx W ho hc hw hsup
  have hw' : closure W ⊆ V \ {p} := fun x hcl =>
    ⟨hw hcl, fun he => hp ((show x = p from he) ▸ hw hcl)⟩
  obtain ⟨ε, Φ, e, hε, h0, hflow, hen, htest⟩ := h X hx W ho hc hw' hsup
  have hpw : p ∉ W := fun hmem => hp (hw (subset_closure hmem))
  have hz : X p = 0 := by
    by_contra hn
    exact hpw (hsup (subset_closure hn))
  let Ψ : ℝ → N → N := fun t x => if x = p then p else Φ t x
  refine ⟨ε, Ψ, e, hε, ?_, ?_, ?_, htest⟩
  · funext x
    by_cases hxp : x = p <;> simp only [Ψ, h0, hxp, ↓reduceIte, id_eq]
  · intro x
    by_cases hxp : x = p
    · subst x
      simp only [Ψ, ↓reduceIte]
      exact (isMIntegralCurve_const hz).isMIntegralCurveOn _
    · simp only [Ψ, ite_eq_right hxp]
      exact hflow x
  · intro t ht
    have him : Ψ t '' S = Φ t '' S := by
      apply Set.image_congr
      intro x hxS
      exact ite_eq_right (show x ≠ p from fun he => hs (he ▸ hxS))
    rw [Set.image_insert_eq, him, show Ψ t p = p from ite_eq_left rfl]
    exact (hen t ht).insert_of_notMem hpw

end RemovableSingularityLean
