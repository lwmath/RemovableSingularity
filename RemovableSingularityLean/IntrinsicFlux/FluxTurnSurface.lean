/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellEnergy
public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCells
import RemovableSingularityLean.IntrinsicFlux.FluxRegular

/-!
# A common family of cells with the surface turning estimate

§5. Fix the scale independently of the
surface and the test. Each contributing cell carries the estimate with
the same constant. The comparison uses the whole image up to the tie
and retains the trace on the parametrized core circle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory
open Metric
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_turn_surface {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H r k₀ : ℝ, 0 ≤ H ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < k₀ ∧ k₀ ≤ 1 / 128 ∧
      ∀ {k : ℝ}, 0 < k → k ≤ k₀ → ∀ {S U V K L : Set E3} {d : ℝ},
      embedded_surface S → FluxPatchStationary F S → proper_in S U → IsOpen U → IsOpen V →
      IsCompact K → K ⊆ U ∩ ball (0 : E3) (1 / 4) → IsCompact L → L ⊆ U →
      0 < d → d ≤ r →
      (∀ x ∈ S ∩ V, closedBall x d ⊆ K) → (∀ p ∈ S ∩ K, closedBall p (2*d) ⊆ L) →
      ∃ P : Set E3, P.Finite ∧ P ⊆ S ∩ K ∧
        P.PairwiseDisjoint (fun p => {x ∈ S | D S p x < E (k * R S d p)}) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) ∧
        (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
          d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
          R S d p * (1 + gapBaseCurvature S x) ≤ 2) ∧
        (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (2 * (k * R S d p / 20)) →
          (fluxRadius S P d k x)⁻¹ ≤ 40 / (k * d) * (1 + gapBaseCurvature S x)) ∧
        (∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧
          k * R S d x / 20 ≤ fluxRadius S P d k x ∧
          fluxRadius S P d k x ≤ 5 / 4 * R S d x ∧
          fluxRadius S P d k x ≤ (1 + 2*k + k/20) * d ∧ fluxRadius S P d k x < 2*d) ∧
        (∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V,
          edist (fluxRadius S P d k x) (fluxRadius S P d k y) ≤ D S x y) ∧
        (∀ x ∈ S ∩ V, x ∉ P →
          ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
            (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
            (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
            ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
              ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧
                fluxRadius S P d k y ≤ u y) ∧
        ∀ p ∈ P, (∃ x ∈ S, closedBall x (13/4*d) ⊆ V ∧
          fluxEnvelope S P d k x = fluxCost S d k p x) →
        ∃ (a b : E3) (δ : ℝ) (A : Q → E3 × E3), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
          MassFlowOn S A (Ioo (-δ) (2*d)) ∧ (∀ θ, A (0,θ) = (p,rayDirection a b θ)) ∧
          InjOn (rayDirection a b) (Ioc (-π) π) ∧
          (∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y → fluxEnvelope S P d k y < ⊤ →
            fluxRadius S P d k y < 2*d →
            ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T) ∧
          let s := fluxRadius S P d k
          let l := k * R S d p / 20
          let J := fluxParams S P d k p A
          let X := fun q => (A q).1
          (AEMeasurable (fluxError S s) ((surfaceMeasure E3).restrict (X '' J)) ∧
            ∀ w : E3 → ℝ≥0∞, (∫⁻ y in X '' J, w y ∂surfaceMeasure E3) =
              E svAreaFactor * ∫⁻ q in J, w (X q) * E (fluxPolarDensity A q)) ∧
          (∀ θ ∈ Ioc (-π) π, let γ := fun t => X (t,θ)
            ∃ T ∈ Ico (2*l) (2*d),
              (∀ t ∈ Ico 0 (2*d), s (γ t) = l + t ↔ t ≤ T) ∧
              γ T ∈ fluxInterface S s ∧
              (∀ t ∈ Ioo 0 T, γ t ∉ fluxInterface S s ∧ fluxIncoming S s (γ t) = {(A (t,θ)).2}) ∧
              ∀ t ∈ Ioo 0 T, fluxError S s (γ t) = fluxPolarError A l (t,θ)) ∧
          let Γ := fun θ => X (l,θ)
          BijOn Γ (Ioc (-π) π) {x ∈ S | D S p x = E l} ∧
          (∀ θ ∈ Ioc (-π) π, 0 < ‖deriv Γ θ‖ ∧ s (Γ θ) = l + l) ∧
          ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
            E svAreaFactor * fluxCircleTrace s f Γ ≤
              E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
                (∫⁻ y in X '' J, fluxEnergy S f y ∂surfaceMeasure E3) ∧
            (∫⁻ y in X '' J, fluxMoments S s f y ∂surfaceMeasure E3) ≤
              E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
                ∫⁻ y in X '' J, fluxEnergy S f y ∂surfaceMeasure E3 := by
  obtain ⟨H,r,k₀,hH,hr,hr',hk₀,hk₀',hturn⟩ := flux_turn_cells hl hb hh hf hell
  obtain ⟨r₁,hr₁,_,hreg⟩ := flux_regular_fans hl hb hh hf hell
  refine ⟨H,min r r₁,k₀,hH,lt_min hr hr₁,(min_le_left _ _).trans hr',hk₀,hk₀',?_⟩
  intro k hk hk' S U V K L d hs hstat hp ho hv hK hKU hL hLU hd hd' hm hn
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,hmin,hfan⟩ :=
    hturn hk hk' hs hstat hp ho hv hK hKU hL hLU hd hd₁ hm hn
  refine ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,hmin,?_⟩
  intro p hpp hx
  obtain ⟨a,b,δ,A,hδ,ha,hb,hab,hA,h0,hinj,hcov,j₀,hj⟩ := hfan p hpp hx
  refine ⟨a,b,δ,A,hδ,ha,hb,hab,hA,h0,hinj,hcov,?_,?_,?_⟩
  · refine flux_cell_measure (j := j₀) hs hp ho (hPK.trans inter_subset_left) hpp hd hk hδ hA h0 hinj ?_
    intro θ hθ
    obtain ⟨hj',T,hT,hstop,_,_,herr,_⟩ := hj θ hθ
    exact ⟨hj',T,hT.2,hstop,herr⟩
  · intro θ hθ
    obtain ⟨_,T,hT,hstop,hend,hint,herr,_⟩ := hj θ hθ
    exact ⟨T,hT,hstop,hend,hint,herr⟩
  have hi := hreg hs hp ho hstat (mem_ball_zero_iff.mp (hKU (hPK hpp).2).2)
    hδ hd hd₂ hA h0 ha hb hab
  refine flux_cell_energy (j₀ := j₀) (H := H) hs hp ho (hPK.trans inter_subset_left)
    hpp hk hd hH hδ hA h0 hinj hsep hcov ?_ hj
  intro q hq
  obtain ⟨G,he,hG,_,_,hw⟩ := hi q hq
  exact ⟨G,he,hG,hw.mono fun _ h => h.2.1⟩

end RemovableSingularityLean.IntrinsicFlux
