/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarCancel
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledEstimate
public import RemovableSingularityLean.IntrinsicFlux.FluxPolarWedge

/-!
# Cancellation of the angular derivative on a polar branch

§5. Use the same B and β in the radial derivative
and in the wedge. The angular derivative cancels, leaving the
polar error controlled by the two-moment estimate. Choose both
smooth covectors before translating and scaling.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

local notation "Q" => ℝ × ℝ

theorem flux_scaled_correction {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B₀ : Data → Cov, ∃ β₀ : E3 × E3 → Cov, ∃ L : ℝ, 0 < L ∧
      ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      let B := B₀ ∘ fluxScaleFrame c τ
      let β := β₀ ∘ fluxScalePoint c τ
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ L) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) ∧
      ∀ {S W : Set E3} {A : Q → E3 × E3} {d δ t θ r₀ : ℝ}
        {j m : ℝ → ℝ} {G : E3 → Q} {g : E3 → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary F' S →
      0 < δ → MassFlowOn S A (Ioo (-δ) (2*d)) → t ∈ Ioo 0 (2*d) → 0 < r₀+t →
      ContDiffAt ℝ 1 G (A (t,θ)).1 → G (A (t,θ)).1 = (t,θ) →
      (∀ᶠ q in 𝓝 (t,θ), G (A q).1 = q) →
      (∀ᶠ y in 𝓝[S] (A (t,θ)).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y) →
      (∀ r ∈ Ico 0 (2*d),
        let J := fderiv ℝ (fun y => (A y).1) (r,θ)
        ⟪J (1,0),J (1,0)⟫ = 1 ∧ ⟪J (1,0),J (0,1)⟫ = 0 ∧
        ⟪J (0,1),J (0,1)⟫ = j r ^ 2 ∧ HasDerivAt j (m r) r ∧ r/2 ≤ j r) →
      defines_surface_at 2 g S (A (t,θ)).1 → (A (t,θ)).1 ∈ K →
      let x := (A (t,θ)).1
      let N := gapLocalNormal g
      let E := fluxPolarFrame A G g
      let e := fluxOrientedFrame (N x) (A (t,θ)).2
      let a := fun r => fluxRadialA F' S (A (r,θ)).1 (A (r,θ)).2
      let k := gapBaseCurvature S x
      let u := fluxPolarError A r₀ (t,θ)
      |fluxWedge B N E x + (deriv a t - β (x,N x) (fderiv ℝ N x (e 1))) / (r₀+t)| ≤
        2*L*(k^2+k) + |u| * (2*M*k) + (|τ| * C + σ*k)/(r₀+t) := by
  obtain ⟨C,M,hC,hM,h⟩ := flux_scaled_estimate hl hb hh hf hell
  refine ⟨C,M,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S W A d δ t θ r₀ j m G g hs hp ho hstat hδ hA ht hr hG h₀ hi hback hjac hg hx
    x N E e a k u
  have ht' : t ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  have hu := (hA t ht' θ).1
  have hm : ∀ᶠ r in 𝓝 t, (A (r,θ)).1 ∈ S :=
    (isOpen_Ioo.eventually_mem ht').mono fun r h => (hA r h θ).1.1
  have hrad := (hest (γ := fun r => (A (r,θ)).1) (V := fun r => (A (r,θ)).2)
    (t := t) hs hstat hx hg hu hm).2
  have hw := flux_polar_wedge hs hp ho hδ hA ht hG h₀ hi hjac hback hg hB
    (L := L) (fun p h => (hc p h).2.2.2) hx
  have hrate := flux_polar_rate hs hp ho hδ hA ht hjac r₀
  have hn : ‖N x‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨he,hperp⟩ := flux_oriented_frame hn hu.2.1 (flux_unit_normal hs hg hu hm).1
  have hm' := flux_frames_mem hx hn he hperp
  refine flux_polar_cancel (M := M) (k := k) (σ := σ) (C := |τ| * C) (L := L)
    (r := fluxAngularD B ((x,N x),e) (fderiv ℝ N x (e 0))) hr hrate ?_ hrad hw
  rw [← Real.norm_eq_abs]
  exact ((fluxAngularD B ((x,N x),e)).le_of_opNorm_le (hc _ hm').2.2.1 _).trans
    (mul_le_mul_of_nonneg_left (flux_normal_bound hs hu.1 hg (hperp 0) (he.1 0))
      (mul_pos zero_lt_two hM).le)
theorem flux_polar_correction {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B : Data → Cov, ∃ β : E3 × E3 → Cov, ∃ L : ℝ, 0 < L ∧
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ L) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) ∧
      ∀ {S W : Set E3} {A : Q → E3 × E3} {d δ t θ r₀ : ℝ}
        {j m : ℝ → ℝ} {G : E3 → Q} {g : E3 → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary F S →
      0 < δ → MassFlowOn S A (Ioo (-δ) (2*d)) → t ∈ Ioo 0 (2*d) → 0 < r₀+t →
      ContDiffAt ℝ 1 G (A (t,θ)).1 → G (A (t,θ)).1 = (t,θ) →
      (∀ᶠ q in 𝓝 (t,θ), G (A q).1 = q) →
      (∀ᶠ y in 𝓝[S] (A (t,θ)).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y) →
      (∀ r ∈ Ico 0 (2*d),
        let J := fderiv ℝ (fun y => (A y).1) (r,θ)
        ⟪J (1,0),J (1,0)⟫ = 1 ∧ ⟪J (1,0),J (0,1)⟫ = 0 ∧
        ⟪J (0,1),J (0,1)⟫ = j r ^ 2 ∧ HasDerivAt j (m r) r ∧ r/2 ≤ j r) →
      defines_surface_at 2 g S (A (t,θ)).1 → (A (t,θ)).1 ∈ K →
      let x := (A (t,θ)).1
      let N := gapLocalNormal g
      let E := fluxPolarFrame A G g
      let e := fluxOrientedFrame (N x) (A (t,θ)).2
      let a := fun r => fluxRadialA F S (A (r,θ)).1 (A (r,θ)).2
      let k := gapBaseCurvature S x
      let u := fluxPolarError A r₀ (t,θ)
      |fluxWedge B N E x + (deriv a t - β (x,N x) (fderiv ℝ N x (e 1))) / (r₀+t)| ≤
        2*L*(k^2+k) + |u| * (2*M*k) + (C + σ*k)/(r₀+t) := by
  obtain ⟨C,M,hC,hM,h⟩ := flux_scaled_correction hl hb hh hf hell
  refine ⟨C,M,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B,β,L,hL,hp⟩ := h σ hσ
  refine ⟨B ∘ fluxScaleFrame 0 1,β ∘ fluxScalePoint 0 1,L,hL,?_⟩
  simpa only [one_smul,zero_add,abs_one,one_mul] using hp 0 1 (by simp)

end RemovableSingularityLean.IntrinsicFlux
