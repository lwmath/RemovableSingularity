/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeEstimates
public import RemovableSingularityLean.Weights.BandCubeIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing on the actual cutoff measure

§6. Localize the two squared norms and the absolute
mixed pairing to the core. The graph estimates need integrability
only on the retained cubes. Their common error is integrated
against the same moment as the physical outputs.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real Filter MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal Topology

local notation "μ" => surfaceMeasure E3

theorem band_cube_surface {δ c η K C ζ β ε : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hη : η < 1) (hc' : c < (1/1000)*η/8)
    (hK : 0 < K) (hC : 0 < C) (hζ : 0 < ζ) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ F : ℝ, 0 ≤ F → ∀ᶠ m : ℝ in atTop,
    let p := bandIntermediate (δ*m)
    let T := bandLength (δ*m)
    let G := exp (c*(δ*m))*F

    ∀ {S A B : Set E3} {W P q E : E3 → ℝ} {Z H : E3 → E3}
      {L : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {τ t : ℝ} {u : Fin 3 → ℝ}
      {s : Finset (ℤ × (Fin 3 → ℤ))},
    embedded_surface S → MeasurableSet A → A ⊆ S → MeasurableSet B →
    (∀ x ∈ A, 0 ≤ relativeCurvatureRadius S x) → ContinuousOn (relativeCurvatureRadius S) A →
    (∀ x ∈ A, 0 ≤ W x * P x) → (∀ x ∈ A, K⁻¹ ≤ q x ∧ q x ≤ K) →
    ContinuousOn W A → ContinuousOn P A → ContinuousOn q A →
    ContinuousOn L A → ContinuousOn Z A → Measurable H → Measurable E →
    0 ≤ τ → τ ≤ ξ →
    let Q := bandCube p t u
    let V := {z | Q z ∈ s}
    let D := fun l => S ∩ {z | Q z = l}
    let ν := bandCubeMass S A W P
    let w := A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x)
    let r := fun x => 1 / (relativeCurvatureRadius S x)^2
    let err := fun x => ((C+2)*ξ + B.indicator (fun _ => G*C) x)*r x
    let X := fun x => L x (Z x) (Z x)
    let Y := fun x => Z x - c • H x
    let O := fun x => L x (Y x) (Y x)
    let U := fun f : E3 → ℝ => fun x => (w x*q x)*f x
    let I := fun d f => ∫ x in d, U f x ∂μ
    IsFiniteMeasure ν → ν Vᶜ ≤ ENNReal.ofReal τ + ENNReal.ofReal τ →
    ν.real B ≤ 24*(2*T/p)*ν.real univ →
    (∀ x ∈ A, X x ∈ Icc 0 (C*r x) ∧ O x ∈ Icc 0 (C*r x) ∧ E x ∈ Icc 0 (C*r x)) →
    (∀ l ∈ s, IntegrableOn (U X) (D l) μ → IntegrableOn (U O) (D l) μ →
      IntegrableOn (U E) (D l) μ → IntegrableOn (U r) (D l) μ → IntegrableOn (U err) (D l) μ →
      I (D l) O ≤ (1+ζ*c)^2 * (I (D l) X + I (D l) err) + I (D l) err ∧
      I (D l) E ≤ β * (4 * I (D l) r + I (D l) err) + I (D l) err) →
    IntegrableOn (U X) S μ ∧ IntegrableOn (U O) S μ ∧ IntegrableOn (U E) S μ ∧
    IntegrableOn (U r) S μ ∧
    √(I S O) ≤ (1+ζ*c)*√(I S X) + c*ε*(1+√(I S r)) ∧
    I S E ≤ (4*β+ε)*I S r + ε := by
  obtain ⟨ξ,hξ,hξ',h⟩ := band_cube_estimates hδ hc hη hc' hK hC hζ hβ hε
  refine ⟨ξ,hξ,hξ',?_⟩
  intro F hF
  filter_upwards [h F hF] with m hm
  intro p T G S A B W P q E Z H L τ t u s hs hA ha hB hd hd' hw hq hW hP hQ hL hZ hH hE
    hτ hτ' Q V D ν w r err X Y O U I hf htail hface hbound hline
  obtain ⟨hmeas,hmeas',hX,hO,hE'⟩ := band_cube_integrable (c := c) hA ha hK hd hd' hw hq
    hW hP hQ hL hZ hH hE hf hbound
  have hp : 0 < p := by unfold p; rw [band_intermediate];exact exp_pos _
  have ht : 0 < T := exp_pos _
  have hV : MeasurableSet V := (band_cube_measurable p t u) s.measurableSet
  have hr : IntegrableOn (U r) S μ :=
    (band_cube_charge hA ha hB hV hd hw hK hτ (by positivity : 0 ≤ 24*(2*T/p)) hq
      hf htail hface hmeas hmeas').1
  have herr : IntegrableOn (U err) S μ := by
    have he : U err = fun x =>
        ((C+2)*ξ)*U r x + G*C*(B.indicator (U r) x) := by
      funext x
      by_cases hx : x ∈ B
      · simp only [U,err,indicator_of_mem hx]
        ring
      simp only [U,err,indicator_of_notMem hx]
      ring
    rw [he]
    exact (hr.const_mul _).add ((hr.indicator hB).const_mul _)
  have heq (f : E3 → ℝ) : (fun x => (w x*q x)*A.indicator f x) = U f := by
    funext x
    by_cases hx : x ∈ A
    · exact congrArg ((w x*q x)*·) (indicator_of_mem hx f)
    simp only [U,w,indicator_of_notMem hx,zero_mul]
  have happ (f : E3 → ℝ) (x : E3) : (A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x) x*q x) *
      A.indicator f x = U f x := congrFun (heq f) x
  refine ⟨hX,hO,hE',hr,?_⟩
  have hh := hm (X := A.indicator X) (O := A.indicator O) (M := A.indicator E)
    hs hA ha hB hd hw hq hτ hτ' hf htail hface hmeas hmeas'
    (by rw [heq];exact hX) (by rw [heq];exact hO) (by rw [heq];exact hE')
    (fun x _ => by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact (hbound x hx).1.1
      rw [indicator_of_notMem hx])
    (fun x _ => by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx,indicator_of_mem hx]
        exact ⟨(hbound x hx).2.1.2,(hbound x hx).2.2.2⟩
      rw [indicator_of_notMem hx,indicator_of_notMem hx]
      constructor <;> positivity)
    (by
      intro l hl
      have hsub : D l ⊆ S := inter_subset_left
      simp only [happ]
      exact hline l hl (hX.mono_set hsub) (hO.mono_set hsub) (hE'.mono_set hsub)
        (hr.mono_set hsub) (herr.mono_set hsub))
  simp only [happ] at hh
  exact hh

end RemovableSingularityLean.Weights
