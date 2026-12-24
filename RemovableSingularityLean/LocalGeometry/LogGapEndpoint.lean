/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapPatch
public import RemovableSingularityLean.LocalGeometry.LogGapStationary
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Euler equation for a localized height test in Euclidean space

§2. The geometric energy input is the ordinary normal graph formula
on explicit sets, with a constant contribution from the unchanged part.
Use a localized ambient variation to identify those sets with the images
in the stationarity test. No differentiability of the chosen flow in its
initial data is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter Bundle
open scoped ContDiff Bundle Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {L : ∀ x, ℝ × T x → ℝ}
  {w : ∀ x, ℝ × T x} {ψ : E → ℝ} {s k : Set E}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {δ : ℝ}

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)

/-- In an isolated graph patch, pass from stationarity to the endpoint equation.
Here `h` and `w` represent the endpoint height and its jet, respectively.
The area formula and regularity of the density are explicit geometric inputs. -/
theorem gapEulerIntegrand_of_patch
    {X n : E → E₃} {h : E → ℝ} {Y : E₃ → E₃} {U : Set E} {r : ℝ}
    {G : (x : E₃) → TangentSpace I₃ x → ℝ} {S V W : Set E₃}
    (hstat : stationary G S V)
    (ho : IsOpen W) (hcompact : IsCompact (closure W)) (hV : closure W ⊆ V)
    (hku : k ⊆ U) (hψ : ContinuousOn ψ k) (hsupp : ∀ x ∈ U \ k, ψ x = 0)
    (hn : ∀ x ∈ k, ‖n x‖ = 1)
    (hg : ContinuousOn (fun x => X x + h x • n x) k)
    (hkw : (fun x => X x + h x • n x) '' k ⊆ S ∩ W)
    (hpatch : S ∩ W ⊆ (fun x => X x + h x • n x) '' U)
    (hY : ContDiff ℝ 1 Y) (hr : 0 < r)
    (hext : ∀ x ∈ U, ∀ b : ℝ, |b| < r → Y (X x + (h x + b) • n x) = ψ x • n x)
    (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s) (hμ : μ k ≠ ⊤)
    (hjet : ∀ x ∈ s \ k, gapTestJet R ψ x = 0)
    (hδ : 0 < δ)
    (hd : ∀ x ∈ k, ∀ t ∈ Icc (-δ) δ,
      DifferentiableAt ℝ (L x) (w x + t • gapTestJet R ψ x))
    (hval : ∀ t ∈ Icc (-δ) δ,
      ContinuousOn (fun x => L x (w x + t • gapTestJet R ψ x)) k)
    (hder : ContinuousOn (fun p : ℝ × E =>
      fderiv ℝ (L p.2) (w p.2 + p.1 • gapTestJet R ψ p.2) (gapTestJet R ψ p.2))
      (Icc (-δ) δ ×ˢ k))
    (harea : ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e : ℝ, has_energy G
      ((S \ (fun x => X x + h x • n x) '' k) ∪
        (fun x => X x + (h x + t * ψ x) • n x) '' k) W e →
      e = C + ∫ x in k, L x (w x + t • gapTestJet R ψ x) ∂μ) :
    IntegrableOn (gapEulerIntegrand R L w ψ) s μ ∧
    (∫ x in s, gapEulerIntegrand R L w ψ x ∂μ) = 0 := by
  obtain ⟨Z, hZ, -, hZW, hmove⟩ :=
    exists_gap_patch_variation hk hku hψ hsupp hn hg ho hkw hpatch hY hr hext
  let Z' : (y : E₃) → TangentSpace I₃ y := fun y => Z y
  have hv : ContMDiff I₃ (I₃).tangent 1 (fun y => Bundle.TotalSpace.mk' E₃ y (Z' y)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := Z')).mpr hZ
  have h0 := hval 0 (show (0 : ℝ) ∈ Icc (-δ) δ from ⟨neg_nonpos.mpr hδ.le, hδ.le⟩)
  simp only [zero_smul, add_zero] at h0
  refine gapEulerIntegrand_of_stationary hstat hv ho hcompact hV hZW hs hk hks hμ hjet
    hδ hd (fun t ht => (hval t ht).sub h0) hder ?_
  intro a Φ e ha hΦ hflow he
  have hf : ∀ y, IsIntegralCurveOn (fun t => Φ t y) (fun _ => Z) (Ioo (-a) a) := by
    intro y t ht
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact (hflow y t ht).hasFDerivWithinAt
  obtain ⟨C, hC⟩ := harea
  have henergy : ∀ᶠ t in 𝓝 (0 : ℝ),
      e t = C + ∫ x in k, L x (w x + t • gapTestJet R ψ x) ∂μ := by
    filter_upwards [hmove a Φ ha hΦ hf, Ioo_mem_nhds (neg_lt_zero.mpr ha) ha, hC]
      with t ht ht' hform
    apply hform
    rw [← ht.2.2]
    exact he t ht'
  have he0 := henergy.self_of_nhds
  simp only [zero_smul, add_zero] at he0
  have hi {f : E → ℝ} (hc : ContinuousOn f k) : IntegrableOn f k μ := by
    obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc
    exact Integrable.mono' (integrableOn_const (C := B) hμ)
      (hc.aestronglyMeasurable hk.measurableSet)
      (by filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hB x hx)
  filter_upwards [henergy, Icc_mem_nhds (neg_neg_of_pos hδ) hδ] with t ht ht'
  rw [ht, he0, add_sub_add_left_eq_sub, integral_sub (hi (hval t ht')) (hi h0)]

end RemovableSingularityLean.LocalGeometry
