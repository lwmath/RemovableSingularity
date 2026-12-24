/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Flow
public import RemovableSingularityLean.Foundations.Extension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Independence of the localization in the variation test

§1 and §2. Two energy windows containing the support need
not be nested. Off their intersection the flow fixes the surface as a
germ, so the two changes in energy agree exactly.
-/

public section

open Set Filter Bundle MeasureTheory
open scoped Bundle ContDiff Manifold Topology

namespace RemovableSingularityLean

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N]
    {G : (x : N) → TangentSpace I₃ x → ℝ} {S T W V : Set N} {a b : ℝ}

/-- The local energy only sees the germs at points of the window. -/
theorem has_energy.congr_surface (h : has_energy G S W a)
    (he : ∀ x ∈ W, S =ᶠ[𝓝 x] T) : has_energy G T W a := by
  have hw : T ∩ W = S ∩ W := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).mem_iff.self_of_nhds.mpr h.1, h.2⟩,
      fun h => ⟨(he x h.2).mem_iff.self_of_nhds.mp h.1, h.2⟩⟩
  obtain ⟨hm, d, hi, hd, ha⟩ := h
  unfold has_energy
  rw [hw]
  refine ⟨hm, d, hi, ?_, ha⟩
  intro x hx
  obtain ⟨hxs, f, ν, hf, hent⟩ := hd x hx
  exact ⟨(he x hx.2).mem_iff.self_of_nhds.mp hxs, f, ν, hf.congr (he x hx.2), hent⟩

/-- Split the measured energy by an arbitrary measurable set. -/
theorem has_energy.split (h : has_energy G S W a) (hv : MeasurableSet V) :
    ∃ c d : ℝ, has_energy G S (W ∩ V) c ∧ has_energy G S (W \ V) d ∧ c + d = a := by
  obtain ⟨hm, f, hf, hd, rfl⟩ := h
  have he : S ∩ (W \ V) = (S ∩ W) \ V :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  unfold has_energy
  rw [← inter_assoc, he]
  exact ⟨_, _, ⟨hm.inter hv, f, hf.mono_set inter_subset_left,
    fun x hx => hd x hx.1, rfl⟩, ⟨hm.diff hv, f, hf.mono_set sdiff_subset,
    fun x hx => hd x hx.1, rfl⟩, integral_inter_add_sdiff hv hf⟩

variable [IsManifold I₃ ∞ N] {X : (x : N) → TangentSpace I₃ x}
    {Φ : ℝ → N → N} {ε t : ℝ}

omit [RiemannianBundle (fun x : N => TangentSpace I₃ x)] [MeasurableSpace N] [BorelSpace N] in
/-- The entire deformed surface agrees locally with the undeformed
surface off the closed support. Injectivity excludes incoming points. -/
theorem variation_flow_germ
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hφ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (ht : t ∈ Ioo (-ε) ε) {x : N} (h : x ∉ closure {y | X y ≠ 0}) :
    (Φ t '' S) =ᶠ[𝓝 x] S := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
  have he : Φ t y = y := variation_flow_fixed hx hφ hf
    (Classical.byContradiction fun hn => hy (subset_closure hn)) ht
  change y ∈ Φ t '' S ↔ y ∈ S
  constructor
  · rintro ⟨z, hz, hez⟩
    exact variation_flow_injective hx hφ hf ht (hez.trans he.symm) ▸ hz
  · exact fun hz => ⟨y, hz, he⟩

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- The first and second variations are independent of the window since
even the finite energy increments agree. -/
theorem variation_energy_increment (hG : elliptic_integrand G)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hφ : Φ 0 = id) (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε))
    (ht : t ∈ Ioo (-ε) ε) (hw : MeasurableSet W) (hv : MeasurableSet V)
    (hsw : closure {x | X x ≠ 0} ⊆ W) (hsv : closure {x | X x ≠ 0} ⊆ V)
    {c d : ℝ} (ha : has_energy G S W a) (hb : has_energy G S V b)
    (hc : has_energy G (Φ t '' S) W c) (hd : has_energy G (Φ t '' S) V d) :
    c - a = d - b := by
  obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := ha.split hv
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hb.split hw
  obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hc.split hv
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := hd.split hw
  rw [inter_comm V W] at hb₁ hd₁
  have hw' : c₂ = a₂ := (hc₂.congr_surface
    (fun _ hz => variation_flow_germ hx hφ hf ht (fun h => hz.2 (hsv h)))).unique ha₂ hG
  have hv' : d₂ = b₂ := (hd₂.congr_surface
    (fun _ hz => variation_flow_germ hx hφ hf ht (fun h => hz.2 (hsw h)))).unique hb₂ hG
  rw [hw', hv', ha₁.unique hb₁ hG, hc₁.unique hd₁ hG, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]

end RemovableSingularityLean
