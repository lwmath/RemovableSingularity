/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDivIdentify
public import RemovableSingularityLean.Weights.BandMomentCurlIdentify
public import RemovableSingularityLean.Weights.BandCurlProductJet
public import RemovableSingularityLean.Weights.BandCurlEnergy
import RemovableSingularityLean.FiniteGenus.NormalCharts
import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# The annular derivative estimate before integration

§7. The two weak equations and the component approximations
refer to the same field on a neighborhood of the active set.
The frame is chosen only after removing a single null set.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric FiniteGenus LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_derivative_point {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
    ∀ {S V W U P D : Set E3} {H d k : ℝ} {F : E3 → E3 → ℝ}
      {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
      {N Y Y₀ : E3 → E3} {L M : Fin 3 → E3 → E3} {d' E : E3 → ℝ},
    embedded_surface S → IsOpen U → proper_in S U →
    S ⊆ closedBall (0:E3) 1 → μ S < ⊤ →
    FluxTurnSelection S V W H d k P A T →
    ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
    (∀ x ∈ S, ∀ z (c : ℝ), F x (c • z) = |c| * F x z) →
    (∀ x ∈ S, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    (∀ x : E3, x ∈ D → (∀ w : E3, ⟪N x,w⟫ = 0 → ν * ‖w‖^2 ≤ joP F (x,N x) w w) ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,N x)‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,N x)‖ ≤ K) →
    (∀ x ∈ S, ⟪N x,Y x⟫ = 0) →
    D ⊆ S ∩ V → MeasurableSet D → (∀ x ∈ D, Y₀ =ᶠ[𝓝[S] x] Y) →
    (∀ x ∈ D, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ x ∈ O ∧
      (∀ y ∈ S ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal S y y = m y ∨ gapBaseNormal S y y = -m y)) ∧
      IntegrableOn d' (S ∩ O) μ ∧ IntegrableOn b (S ∩ O) μ ∧
      higherLocalTest S O 1 d' 0 (bandHeightFlux F S Y₀) 0 ∧
      higherLocalTest S O 1 b 0 (bandCurlFlux m Y₀) 0 ∧
      ∀ᵐ y ∂(μ).restrict (S ∩ O), E y = |b y|) →
    let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
    let approx := fun (V : E3 → E3) (D : Fin 3 → E3 → E3) =>
      ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (D i) 2 ((μ).restrict S) ∧
        Tendsto (fun n => eLpNorm (gradient (ψ n) - D i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
        (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (V y i))) ∧
        Tendsto (fun n => eLpNorm (ψ n - fun y => V y i) 2 ((μ).restrict S)) atTop (𝓝 0)
    approx Y L → approx Z M →
    ∀ᵐ x ∂(μ).restrict D,
      let s := fluxRadius S P d k x
      let B := ∑ i : Fin 3, N x (i+2) * bandCurlPair (N x) (L i x) (L (i+1) x)
      let D₀ := ∑ i : Fin 3, ‖svProj (N x) (L i x)‖^2
      let D₁ := ∑ i : Fin 3, ‖svProj (N x) (M i x)‖^2
      s^2*D₁ ≤ C*(s^2*((d' x)^2+(E x)^2)+‖Y x‖^2) +
        Λ*(4*ν^2*K*(s^2*B) - ν^3/2*(s^2*D₀)) := by
  obtain ⟨C,Λ,hC,hΛ,hpoint⟩ := band_curl_energy hν hK
  refine ⟨C,Λ,hC,hΛ,?_⟩
  intro S V W U P D H d k F A T N Y Y₀ L M d' E hs ho hp hs' hm hsel hc hn hh hf
    hell ht hd hmD he hw Z approx hL hM
  have hD : D ⊆ S := hd.trans inter_subset_left
  have hF (x) (hx : x ∈ S) := hf x hx _ (hn _ hx).1
  have hj := band_curl_product_jet hs ho hp hs' hm hc hn hh hF ht hL hM
  have hcurl := band_moment_curl_identify (E := E) hs hs' hm ho hp hc hn hL hD he (by
    intro x hx
    obtain ⟨m,O,b,hu,hx',hu',_,hi,_,hb,hE⟩ := hw x hx
    exact ⟨m,O,b,hu,hx',hu',hi,hb,hE⟩)
  have hdiv := band_moment_div_identify (d := d') hs hs' hm ho hp hc hn
    (fun x hx => hf x hx _ (norm_gapBaseNormal hs hx)) hh hD he (by
      intro x hx
      obtain ⟨_,O,_,hu,hx',_,hi,_,hb,_⟩ := hw x hx
      exact ⟨O,hu,hx',hi,hb⟩) hM
  filter_upwards [ae_restrict_mem hmD,ae_restrict_of_ae_restrict_of_subset hD hj,
    hcurl,hdiv] with x hx hjet hE htr
  obtain ⟨g,hg,hng,hJ⟩ := hjet
  have hn' := (hn x (hD hx)).1
  have heq := hng.self_of_nhdsWithin (hD hx)
  obtain ⟨_,hgu,_,hker⟩ := (gap_local_normal_eventually hg).self_of_nhds
  obtain ⟨φ,hφ⟩ := normal_chart_of_equation (hD hx) hg hgu hker
  let c := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨hc₀,hc₁⟩ := higher_tangent_frame hφ c
  let e := fderiv ℝ φ 0 (c 0)
  let b := tubeCross (N x) e
  have he₀ : ‖e‖ = 1 := hc₀.norm_eq_one 0
  have he₁ : ⟪N x,e⟫ = 0 := by rw [heq]; exact hc₁ 0
  have hf₀ := (flux_oriented_frame hn' he₀ he₁).1
  have hb₀ : ‖b‖ = 1 := hf₀.norm_eq_one 1
  have hperp : ⟪e,b⟫ = 0 := hf₀.2 (show (0:Fin 2) ≠ 1 by decide)
  have hor : tubeCross e b = N x := by
    unfold b
    rw [tubeCross_cross,real_inner_self_eq_norm_sq,he₀,one_pow,one_smul,
      real_inner_comm (N x) e,he₁,zero_smul,sub_zero]
  have hneg : tubeCross (N x) b = -e := by
    unfold b
    rw [tubeCross_cross,he₁,zero_smul,real_inner_self_eq_norm_sq,hn',one_pow,one_smul,zero_sub]
  let R := fun (G : Fin 3 → E3 → E3) (v : E3) =>
    (WithLp.toLp 2 (fun i => ⟪G i x,v⟫) : E3)
  have hR (G : Fin 3 → E3 → E3) (v : E3) (i : Fin 3) : R G v i = ⟪G i x,v⟫ := rfl
  obtain ⟨h₁,h₂,h₃⟩ := hell x hx
  refine hpoint (L := fun i => L i x) (M := fun i => M i x)
    hs (hd hx) hsel hg heq hor hn' he₀ hb₀ hperp (hF x (hD hx)) (hh x (hD hx)) h₁ h₂ h₃
    hJ (hR L e) (hR L b) (hR M e) (hR M b) ?_ ?_
  · rw [← band_moment_curl_frame (L := fun i => L i x) hor (hR L e) (hR L b)]
    exact hE.symm
  simpa only [neg_mul] using htr e b (R M e) (R M b) hor rfl hneg (hR M e) (hR M b)

end RemovableSingularityLean.Weights
