/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleFans
public import RemovableSingularityLean.IntrinsicFlux.FluxArcTransfer
public import RemovableSingularityLean.IntrinsicFlux.FluxMixedJump
public import RemovableSingularityLean.IntrinsicFlux.FluxVertexNull
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalCell
public import RemovableSingularityLean.IntrinsicFlux.FluxStopUpper
import RemovableSingularityLean.IntrinsicFlux.FluxTerminalMeasurable
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreEnergy
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSurface
public import RemovableSingularityLean.IntrinsicFlux.FluxCorrectionIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxCore
public import RemovableSingularityLean.IntrinsicFlux.FluxCurvatureRadius
import RemovableSingularityLean.IntrinsicFlux.FluxSupport
import RemovableSingularityLean.IntrinsicFlux.FluxEnergyFinite
public import RemovableSingularityLean.IntrinsicFlux.FluxBoundary
import RemovableSingularityLean.IntrinsicFlux.FluxCircleExterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedSum
public import RemovableSingularityLean.IntrinsicFlux.FluxCostMeasurable
import Mathlib.Tactic.Choose

/-!
# Core integrals, circle traces and the two divergence moments

§5. Fix the finite selection independently
of the test. The support buffer gives coverage. Disjointness off the
terminal null sets keeps the constant independent of the number of centers.
The weighted arclength bound has the surface area normalization on the
left. The test vanishes on all omitted core circles. At each nonzero
point of the test the participating circles describe the relative
frontier exactly. The same selection supplies the geometric conditions
for the scaled curvature radius at §5. The support buffer gives
compact support and finite energy without a separate integrability assumption.
At §5 we also bound the terminal angular trace by the energy
with the moving curvature supremum on the same cells. At each tie
in the buffered region the pairs of centers and angles correspond
bijectively to the incoming velocities. For every ordered pair over a
regular arc point, the inverse angle has nonzero derivative and the
angular Jacobian equals half the jump times the speed of the arc.
The two terminal traces on each piece of an injective arc add up to
the arclength integral weighted by this jump. On the regular interface
where the test is nonzero every disjoint countable arc partition gives
the full terminal angular trace. Such a partition exists. The same
identification applies to the jump mass and mixed term, and the jump
mass is finite. Young gives an arbitrary small coefficient on this
mass for the mixed jump term of §5. The same cells
identify the intrinsic error before each tie. The two moments bound
the integrated polar correction cost with no loss in the center count.
On the same exterior we have an exact area formula for supported
weights and measurable representatives for the moments and the cost.
Every measurable signed density dominated on the strict intervals
then has a finite integral with this bound.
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

/-- Keep the centers, polar flows, stopping times and integral estimates together. -/
@[expose] def FluxTurnSelection (S V K : Set E3) (H d k : ℝ) (P : Set E3)
    (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ) : Prop :=
  P.Finite ∧ P ⊆ S ∩ K ∧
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
  (∀ b ∈ Ioc (0 : ℝ) (1/4), let ℓ := fun x => b * fluxRadius S P d k x
    (∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V, edist (ℓ x) (ℓ y) ≤ D S x y) ∧
    ∀ x ∈ S ∩ V, 0 < ℓ x ∧ ℓ x ≤ 1 ∧ ℓ x ≤ R S d x / 2 ∧
      IsCompact (closure {y ∈ S | D S x y < E (ℓ x)}) ∧
      closure {y ∈ S | D S x y < E (ℓ x)} ⊆ S ∩ K ∧
      (∀ y ∈ S, D S x y ≤ E (ℓ x) → ℓ x * gapBaseCurvature S y ≤ 1) ∧
      ℓ x * sSup (gapBaseCurvature S '' {y ∈ S | D S x y < E (ℓ x)}) ≤ 1) ∧
  (∀ f : E3 → ℝ,
    (∫⁻ y in S \ fluxOmega S P d k, E (f y ^ 2 / fluxRadius S P d k y ^ 2) ∂surfaceMeasure E3) ≤
      E (2 * (40 / (k * d)) ^ 2) *
        ∫⁻ y in S \ fluxOmega S P d k, fluxEnergy S f y ∂surfaceMeasure E3) ∧
  let Z := fluxContributing S P V d k
  let Γ := fun p θ => (A p (k * R S d p / 20,θ)).1
  let s := fluxRadius S P d k
  let Y := fluxEndpoint A T
  let J := Z ×ˢ Ioc (-π) π
  (∀ w : E3 → ℝ≥0∞, (∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
    (∫⁻ y in fluxOmega S P d k, w y ∂surfaceMeasure E3) =
      E svAreaFactor * ∑' p : Z, ∫⁻ q in fluxParams S P d k p (A p),
        w (A p q).1 * E (fluxPolarDensity (A p) q)) ∧
  FluxArcTransfer S Z s A T ∧
  (∃ G : E3 × ℝ → E3 → Q,
    (∀ q ∈ J, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q)) ∧
    ∀ q ∈ J, ∀ r ∈ J, q ≠ r → (Y q).1 = (Y r).1 →
      ∀ {γ : ℝ → E3} {t : ℝ}, γ t = (Y q).1 → DifferentiableAt ℝ γ t →
        deriv γ t ≠ 0 → DifferentiableAt ℝ (s ∘ γ) t → (∀ᶠ u in 𝓝 t, γ u ∈ S) →
        let α := fun u => (G q (γ u)).2
        let X := fun z => (A q.1 z).1
        deriv α t ≠ 0 ∧
        |deriv α t| * ‖fderiv ℝ X (T q.1 q.2,q.2) (0,1)‖ =
          ‖(Y q).2 - (Y r).2‖ / 2 * ‖deriv γ t‖) ∧
  (InjOn Y J ∧ (∀ q ∈ J, (Y q).2 ∈ fluxIncoming S s (Y q).1) ∧
    {x ∈ fluxInterface S s ∩ V | fluxVertex S s x}.Countable ∧
    (∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∀ p ∈ Z, (Y (p,θ)).1 ∈ V →
      ¬ fluxVertex S s (Y (p,θ)).1) ∧
    ∀ x ∈ fluxInterface S s, closedBall x (13/4*d) ⊆ V →
      let fiber := {q ∈ J | (Y q).1 = x}
      BijOn (fun q => (Y q).2) fiber (fluxIncoming S s x) ∧
      (¬ fluxVertex S s x →
        (∃ q r, q ≠ r ∧ fiber = {q,r}) ∧
        ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
          ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
          ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
            ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y)) ∧
  (∀ p ∈ Z, let l := k * R S d p / 20
    (∃ (a b : E3) (δ : ℝ), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      MassFlowOn S (A p) (Ioo (-δ) (2*d)) ∧ (∀ θ, A p (0,θ) = (p,rayDirection a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π)) ∧
    (∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → s y < 2*d →
      ∃ t ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A p (t,φ)).1 = y ∧ D S p y = E t) ∧
    UpperSemicontinuousOn (T p) (Ioc (-π) π) ∧
    (∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
      AEMeasurable (fun θ => fluxTerminalWeight S s f (fun q => (A p q).1) (T p θ,θ))
        (volume.restrict (Ioc (-π) π))) ∧
    ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ico (2*l) (2*d) ∧
      (∀ t ∈ Ico 0 (2*d), s (A p (t,θ)).1 = l + t ↔ t ≤ T p θ) ∧
      (A p (T p θ,θ)).1 ∈ fluxInterface S s ∧
      (∀ t ∈ Ioo 0 (T p θ), (A p (t,θ)).1 ∉ fluxInterface S s ∧
        fluxIncoming S s (A p (t,θ)).1 = {(A p (t,θ)).2}) ∧
      ∀ t ∈ Ioo 0 (T p θ), fluxError S s (A p (t,θ)).1 = fluxPolarError (A p) l (t,θ)) ∧
  (∀ u ∈ Ioc (0 : ℝ) (1/4), ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
    E svAreaFactor * (∑' p : Z, fluxAngularTrace S s f (fun q => (A p q).1) (T p)) ≤
      E (4/(u/4)) * ∫⁻ y in S, fluxStarEnergy S s f u y ∂surfaceMeasure E3) ∧
  (∀ p ∈ Z, let l := k * R S d p / 20
    BijOn (Γ p) (Ioc (-π) π) {x ∈ S | D S p x = E l} ∧
    ∀ θ ∈ Ioc (-π) π, ContDiffAt ℝ 1 (Γ p) θ ∧ 0 < ‖deriv (Γ p) θ‖ ∧
      fluxRadius S P d k (Γ p θ) = l + l) ∧
  ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
    (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
    FluxJumpTrace S Z s f A T ∧
    (∀ {C ε : ℝ}, 0 ≤ C → 0 < ε →
      E C * fluxTraceSum Z A T (fun x => f x ^ 2 * gapBaseCurvature S x) ≤
        E (C ^ 2 / (4 * ε)) *
          (∑' p : Z, fluxAngularTrace S s f (fun q => (A p q).1) (T p)) +
        E ε * fluxTraceSum Z A T (fun x => f x ^ 2 / s x)) ∧
    (∃ L, LipschitzOnWith L f S) ∧ HasCompactSupport (S.domRestrict f) ∧
    IsCompact (closure {x ∈ S | f x ≠ 0}) ∧ MeasurableSet (closure {x ∈ S | f x ≠ 0}) ∧
    closure {x ∈ S | f x ≠ 0} ⊆ S ∩ V ∧
    AEMeasurable (fluxEnergy S f) ((surfaceMeasure E3).restrict S) ∧
    (∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3) < ⊤ ∧
    AEMeasurable (fluxMoments S s f) ((surfaceMeasure E3).restrict (fluxOmega S P d k)) ∧
    (∀ L₁ M C σ : ℝ, AEMeasurable (fluxCorrectionCost S s f L₁ M C σ)
      ((surfaceMeasure E3).restrict (fluxOmega S P d k))) ∧
    (∀ p ∈ P, p ∉ Z → ∀ x ∈ S, D S p x = E (k * R S d p / 20) → f x = 0) ∧
    (∀ x : S, f x ≠ 0 →
      (x ∈ frontier (((↑) : S → E3) ⁻¹' fluxOmega S P d k) ↔
        ∃ p ∈ Z, ∃ θ ∈ Ioc (-π) π, Γ p θ = x)) ∧
    E svAreaFactor * (∑' p : Z, fluxCircleTrace (fluxRadius S P d k) f (Γ p)) ≤
      E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
        (∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3) ∧
    (∫⁻ y in fluxOmega S P d k, fluxMoments S (fluxRadius S P d k) f y ∂surfaceMeasure E3) ≤
      E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
        (∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3) ∧
    (∫⁻ y in S, E ((f y / s y)^2) ∂surfaceMeasure E3) < ⊤ ∧
    (∫⁻ y in S, E (f y ^ 2 / s y) ∂surfaceMeasure E3) < ⊤ ∧
    ∀ {L₁ M C σ : ℝ}, 0 ≤ L₁ → 0 ≤ M → 0 ≤ C → 0 ≤ σ →
      let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
      let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
      let w := fluxCorrectionCost S s f L₁ M C σ
      let I := ∫⁻ y in fluxOmega S P d k, w y ∂surfaceMeasure E3
      I < ⊤ ∧ (I ≤
        (E (4*L₁+M) + E M * D₀) * W + E C * (∫⁻ y in S, E (f y ^ 2 / s y) ∂surfaceMeasure E3) +
          E σ * (W ^ (1 / (2 : ℝ)) *
            (∫⁻ y in S, E ((f y / s y)^2) ∂surfaceMeasure E3) ^ (1 / (2 : ℝ)))) ∧
      let J₀ := fun p => fluxParams S P d k p (A p)
      let j := fun p => fluxPolarDensity (A p)
      ∀ v : E3 → Q → ℝ,
        (∀ p ∈ Z, AEMeasurable (v p) (volume.restrict (massBeforeCut (J₀ p)))) →
        (∀ p ∈ Z, ∀ q ∈ massBeforeCut (J₀ p), E |v p q| ≤ w (A p q).1) →
        (∀ p ∈ Z, IntegrableOn (fun q => v p q * j p q) (J₀ p)) ∧
        Summable (fun p : Z => ∫ q in J₀ p, v p q * j p q) ∧
        E svAreaFactor * E |∑' p : Z, ∫ q in J₀ p, v p q * j p q| ≤ I

theorem flux_patch_turn_sum {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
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
      ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ),
        FluxTurnSelection S V K H d k P A T := by
  obtain ⟨H,r,k₀,hH,hr,hr',hk₀,hk₀',hturn⟩ := flux_turn_surface hl hb hh hf hell
  obtain ⟨r₁,hr₁,hterm⟩ := flux_terminal_cell hl hb hh hf hell
  obtain ⟨r₂,hr₂,hangle⟩ := flux_angle_fans hl hb hh hf hell
  refine ⟨H,min r (min r₁ r₂),k₀,hH,lt_min hr (lt_min hr₁ hr₂),
    (min_le_left _ _).trans hr',hk₀,hk₀',?_⟩
  intro k hk hk' S U V K L d hs hstat hp ho hv hK hKU hL hLU hd hscale hm hn
  obtain ⟨hd',hd₁,hd₂⟩ := (show d ≤ r ∧ d ≤ r₁ ∧ d ≤ r₂ by
    simpa only [le_min_iff] using hscale)
  obtain ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,hmin,hfan⟩ :=
    hturn hk hk' hs hstat hp ho hv hK hKU hL hLU hd hd' hm hn
  let Z := fluxContributing S P V d k
  have hZ : Z ⊆ P := fun _ h => h.1
  choose! a b δ A hδ ha hb hab hA h0 hinj hcov harea hrest using
    fun p (h : p ∈ Z) => hfan p h.1 h.2
  let Γ := fun p θ => (A p (k * R S d p / 20,θ)).1
  choose! T hT hstop hend hint herr using
    fun p (h : p ∈ Z) θ (hθ : θ ∈ Ioc (-π) π) => (hrest p h).1 θ hθ
  refine ⟨P,A,T,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,hmin,
    (fun _ h => flux_curvature_radius hs hp hK (hKU.trans inter_subset_left) hd
      (hd'.trans (hr'.trans (by norm_num))) hk hm
      (fun x hx => ⟨(hbnd x hx).1,(hbnd x hx).2.1,(hbnd x hx).2.2.1⟩) h),
    flux_core_energy hs hP (hPK.trans inter_subset_left) hd hk hinv,?_⟩
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  obtain ⟨hi',hv',hfiber⟩ := flux_endpoint_fiber (V := V) (A := A) (T := T)
    hs hp ho hPS hd hk hsep
    (fun p h => ⟨a p,b p,δ p,hδ p h,ha p h,hb p h,hab p h,hA p h,h0 p h,hinj p h⟩)
    (fun p h θ hθ => ⟨hT p h θ hθ,hstop p h θ hθ,fun t ht => (hint p h θ hθ t ht).1⟩)
  have hupper := fun p (h : p ∈ Z) =>
    flux_stop_upper (T := T p) hs (hPK.trans inter_subset_left) (hZ h) hd hk
      (hδ p h) (hA p h) (fun θ => congrArg Prod.fst (h0 p h θ))
      (fun θ hθ => ⟨hT p h θ hθ,hstop p h θ hθ⟩)
  obtain ⟨G,hG⟩ := hangle (T := T) (A := A) hs hp ho hstat hPS hZ
      (fun p h => mem_ball_zero_iff.mp (hKU (hPK (hZ h)).2).2) hd hd₂ hk
      (fun p h => ⟨a p,b p,δ p,hδ p h,ha p h,hb p h,hab p h,hA p h,h0 p h,hinj p h⟩)
      (fun p h θ hθ => by
        have hl := mul_pos hk (cappedRadius_pos hs hd (hPS (hZ h)))
        have ht := hT p h θ hθ
        exact ⟨ht,(hstop p h θ hθ _ ⟨(by positivity : 0 ≤ 2*(k * R S d p / 20)).trans ht.1,
          ht.2⟩).mpr le_rfl⟩)
  let ℓ := fun p => k * R S d p / 20
  have hℓ (p) (h : p ∈ Z) : 0 < ℓ p :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS (hZ h)))) (by norm_num)
  have heq (p) (h : p ∈ Z) (θ) (hθ : θ ∈ Ioc (-π) π) :
      T p θ ∈ Ioo 0 (2*d) ∧ fluxRadius S P d k (A p (T p θ,θ)).1 = ℓ p + T p θ := by
    have ht := hT p h θ hθ
    have ht' := (mul_pos zero_lt_two (hℓ p h)).trans_le ht.1
    exact ⟨⟨ht',ht.2⟩,(hstop p h θ hθ _ ⟨ht'.le,ht.2⟩).mpr le_rfl⟩
  have htr : FluxArcTransfer S Z (fluxRadius S P d k) A T :=
    flux_arc_transfer (hP.subset hZ).countable hi' hG hδ hA hupper heq
  obtain ⟨hcount,hprof⟩ := flux_interface_profiles hs hPS hd hk hsep hmin
  have hnull := flux_vertex_null hcount (fun x hx => (hprof x hx).1) hi' hv'
    (fun q h => hend q.1 h.1 q.2 h.2)
  have hbound (x) (hx : x ∈ S ∩ V) : fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x < 2*d :=
    ⟨(hbnd x hx).1,(hbnd x hx).2.2.2.2⟩
  obtain ⟨herror,hweight⟩ := flux_exterior_area (A := A) (δ := δ) hs hp ho hPS hP hd hk hsep
    hbound hδ hA (fun p h θ => congrArg Prod.fst (h0 p h θ)) hcov
    (fun p h θ hθ => ⟨T p θ,(hT p h θ hθ).2,hstop p h θ hθ,hend p h θ hθ,
      fun t ht => (hint p h θ hθ t ht).1⟩) harea
  refine ⟨hweight,htr,⟨G,hG,fun _ hq _ hr hne => flux_angle_pair hi' hG hq hr hne⟩,
    ?_,?_,?_,?_,?_⟩
  · refine ⟨hi',hv',hcount,hnull,?_⟩
    intro x hx hmarg fiber
    have hxV : x ∈ V := hmarg (mem_closedBall_self (by positivity))
    obtain ⟨_,harr,harc⟩ := hprof x ⟨hx,hxV⟩
    obtain ⟨hb,hdbl⟩ := hfiber x hx hmarg harr
    exact ⟨hb,fun hn => ⟨hdbl hn,harc hn⟩⟩
  · intro p h l
    have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK (hZ h)).1)) (by norm_num)
    refine ⟨⟨a p,b p,δ p,hδ p h,ha p h,hb p h,hab p h,hA p h,h0 p h,hinj p h⟩,
      hcov p h,hupper p h,?_,fun θ hθ =>
        ⟨hT p h θ hθ,hstop p h θ hθ,hend p h θ hθ,hint p h θ hθ,herr p h θ hθ⟩⟩
    intro f htest
    refine flux_terminal_measurable (s := fluxRadius S P d k) hs (hδ p h) (hA p h) hl ?_
      (hupper p h) htest
    intro θ hθ
    have ht := hT p h θ hθ
    exact ⟨ht,(hstop p h θ hθ _ ⟨(mul_pos zero_lt_two hl).le.trans ht.1,ht.2⟩).mpr le_rfl⟩
  · intro u hu f htest
    have hi := flux_image_sum (δ := δ) (A := A) (f := fun _ => 0)
      (g := fluxStarEnergy S (fluxRadius S P d k) f u) (C := E (4/(u/4)))
      hs hp ho (hPK.trans inter_subset_left) hd hk hsep (hP.subset hZ) hZ hδ hA
      (fun p h θ => congrArg Prod.fst (h0 p h θ))
      (fun p h θ hθ => ⟨T p θ,(hT p h θ hθ).2,hstop p h θ hθ,hend p h θ hθ,
        fun t ht => (hint p h θ hθ t ht).1⟩) (fun _ _ => by simp)
    rw [← ENNReal.tsum_mul_left]
    refine hi.1 (fun p => E svAreaFactor *
      fluxAngularTrace S (fluxRadius S P d k) f (fun q => (A p q).1) (T p)) ?_
    intro p h
    exact hterm (T := T p) (A := A p) hs hp ho hstat (hPK.trans inter_subset_left) (hZ h)
      (mem_ball_zero_iff.mp (hKU (hPK (hZ h)).2).2) hd hd₁ hk
      (fun y hy => ⟨(hbnd y hy).1,(hbnd y hy).2.2.1⟩) h.2
      (hδ p h) (ha p h) (hb p h) (hab p h) (hA p h) (h0 p h) (hinj p h)
      (fun θ hθ => ⟨hT p h θ hθ,hstop p h θ hθ⟩) hu htest
  · intro p h l
    refine ⟨(hrest p h).2.1,?_⟩
    intro θ hθ
    refine ⟨?_,(hrest p h).2.2.1 θ hθ⟩
    obtain ⟨T,hT,_⟩ := (hrest p h).1 θ hθ
    have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK (hZ h)).1)) (by norm_num)
    have ht : l ∈ Ioo (-δ p) (2*d) :=
      ⟨(neg_lt_zero.mpr (hδ p h)).trans hl,by
        linarith only [hl,show 2*l ≤ T from hT.1,hT.2]⟩
    have hc : ContDiffAt ℝ 1 (fun t => (l,t)) θ := contDiffAt_const.prodMk contDiffAt_id
    exact ((hA p h l ht θ).2.comp θ hc).fst
  intro f htest hmargin
  have hvf := fun x hx hne => hmargin x hx hne (mem_closedBall_self (by positivity))
  have hjump := flux_jump_trace htr htest.continuousOn hvf
    (fun x hx => (hbnd x hx).2.2.1.trans
      (mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S x) (by norm_num)))
    (hP.subset hZ) hd hδ hℓ hA heq
    (fun q h => hend q.1 h.1 q.2 h.2) hnull (fun x hx => by
    obtain ⟨_,harr,harc⟩ := hprof x ⟨hx.1,hvf x hx.1.1 hx.2.2⟩
    obtain ⟨hb,hdbl⟩ := hfiber x hx.1 (hmargin x hx.1.1 hx.2.2) harr
    exact ⟨hb,hdbl hx.2.1,harc hx.2.1⟩)
  refine ⟨hjump,fun hC hε => flux_mixed_jump hjump htest.continuousOn ?_ hC hε,?_⟩
  · intro x hx hne
    exact (div_pos (mul_pos hk (cappedRadius_pos hs hd hx)) (by norm_num : (0:ℝ) < 20)).trans_le
      (hbnd x ⟨hx,hvf x hx hne⟩).2.1
  obtain ⟨hlip',hc,hsub⟩ := flux_support hp hK (hKU.trans inter_subset_left) hd hm htest hmargin
  have hcomp := flux_support_compact hc
  obtain ⟨hmeas,henergy⟩ := flux_energy_finite hs hlip' hc
  have himg := MeasurableSet.biUnion (hP.subset hZ).countable fun p h =>
    (flux_image_null hs hPS (hZ h) hd hk (hδ p h) (hA p h)
      (fun θ => congrArg Prod.fst (h0 p h θ))).1
  obtain ⟨hmomAE,hcostAE⟩ := flux_cost_measurable hs hP htest.continuousOn himg
    (fun x hx hne => flux_cover (A := A) hP hd hk hbound hcov hx (hmargin x hx.1 hne)) herror
  refine ⟨hlip',hc,hcomp,hcomp.measurableSet,hsub,hmeas,henergy,hmomAE,hcostAE,?_⟩
  have hactive (p) (h : p ∈ P) (x) (hx : x ∈ S) (hf' : f x ≠ 0)
      (he : D S p x = E (k * R S d p / 20)) : p ∈ Z := by
    have hl : 0 < k * R S d p / 20 :=
      div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK h).1)) (by norm_num)
    have hle := he.trans_le (ENNReal.ofReal_le_ofReal (show k * R S d p / 20 ≤
        2 * (k * R S d p / 20) by linarith only [hl]))
    exact ⟨h,x,hx,hmargin x hx hf',
      (flux_core_unique hs (hPK.trans inter_subset_left) hd hk hsep h hle).1⟩
  refine ⟨?_,?_,?_⟩
  · intro p h hn x hx he
    by_contra hf'
    exact hn (hactive p h x hx hf' he)
  · intro x hx
    constructor
    · intro hr
      obtain ⟨p,h,he⟩ := flux_boundary_distance hs hP hr
      have hz := hactive p h x x.property hx he
      exact ⟨p,hz,(hrest p hz).2.1.surjOn ⟨x.property,he⟩⟩
    rintro ⟨p,hz,θ,hθ,he⟩
    rw [flux_boundary_iff hs hP,← he]
    obtain ⟨T,hT,hstop,_⟩ := (hrest p hz).1 θ hθ
    have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK (hZ hz)).1))
      (show (0 : ℝ) < 20 by norm_num)
    refine flux_circle_exterior hs (hPK.trans inter_subset_left) (hZ hz) hd hk hsep
      (hδ p hz) (hA p hz) (congrArg Prod.fst (h0 p hz θ)) (hT.1.trans_lt hT.2) ?_
    intro t ht
    have hu := ht.2.trans hT.1
    exact (hstop t ⟨hl.le.trans ht.1,hu.trans_lt hT.2⟩).mpr hu
  have hi := flux_image_sum (δ := δ) (A := A) (f := fluxMoments S (fluxRadius S P d k) f)
    (g := fluxEnergy S f) (C := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)))
    hs hp ho (hPK.trans inter_subset_left) hd hk hsep (hP.subset hZ) hZ hδ hA
    (fun p h θ => congrArg Prod.fst (h0 p h θ))
    (fun p h θ hθ => by
      obtain ⟨T,hT,hstop,hend,hint,_⟩ := (hrest p h).1 θ hθ
      exact ⟨T,hT.2,hstop,hend,fun t ht => (hint t ht).1⟩)
    (fun p h => ((hrest p h).2.2.2 htest).2)
  have hmom := (flux_moments_cover (A := A) hs hP hd hk hbound hcov hmargin).trans hi.2
  have hpos (x) (hx : x ∈ S ∩ V) : 0 < fluxRadius S P d k x :=
    (div_pos (mul_pos hk (cappedRadius_pos hs hd hx.1)) (by norm_num : (0:ℝ) < 20)).trans_le
      (hbnd x hx).2.1
  obtain ⟨hq,hq₂,hq₁⟩ := flux_ratio_finite hs hv htest.continuousOn hcomp hsub hpos hlip
  refine ⟨?_,hmom,hq₂,hq₁,?_⟩
  · rw [← ENNReal.tsum_mul_left]
    exact hi.1 (fun p => E svAreaFactor * fluxCircleTrace (fluxRadius S P d k) f (Γ p))
      (fun p h => ((hrest p h).2.2.2 htest).1)
  intro L₁ M C σ hL₁ hM hC hσ W D₀ w I
  have hc := flux_correction_integral hs hP htest.continuousOn hq
    (fun x hx hh => hpos x ⟨hx,hvf x hx hh⟩) hmeas hmom hL₁ hM hC hσ
  have hfin : I < ⊤ := by
    refine hc.trans_lt ?_
    have hr : 0 ≤ 1 / (2 : ℝ) := by norm_num
    have he (x : ℝ) : E x < ⊤ := ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top (he _) (he _)⟩) henergy,
        ENNReal.mul_lt_top (he _) hq₁⟩,
      ENNReal.mul_lt_top (he _) (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hr henergy.ne) (ENNReal.rpow_lt_top_of_nonneg hr hq₂.ne))⟩
  refine ⟨hfin,hc,?_⟩
  intro J₀ j v
  refine flux_signed_sum (A := A) (v := v) (hP.subset hZ) hfin
    (fun p h => flux_params_sigma hs (hZ h) hk (hδ p h) (hA p h)
      (fun θ => congrArg Prod.fst (h0 p h θ))) (hweight w ?_)
  intro x hx hn
  exact hmargin x hx (fun hz => hn (by simp [w,fluxCorrectionCost,hz]))

/-- Specialize to the original integrand. -/
theorem flux_turn_sum {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H r k₀ : ℝ, 0 ≤ H ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < k₀ ∧ k₀ ≤ 1 / 128 ∧
      ∀ {k : ℝ}, 0 < k → k ≤ k₀ → ∀ {S U V K L : Set E3} {d : ℝ},
      embedded_surface S → massStationary F S → proper_in S U → IsOpen U → IsOpen V →
      IsCompact K → K ⊆ U ∩ ball (0 : E3) (1 / 4) → IsCompact L → L ⊆ U →
      0 < d → d ≤ r →
      (∀ x ∈ S ∩ V, closedBall x d ⊆ K) → (∀ p ∈ S ∩ K, closedBall p (2*d) ⊆ L) →
      ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ),
        FluxTurnSelection S V K H d k P A T := by
  obtain ⟨H,r,k₀,hH,hr,hr',hk₀,hk₀',h⟩ := flux_patch_turn_sum hl hb hh hf hell
  refine ⟨H,r,k₀,hH,hr,hr',hk₀,hk₀',?_⟩
  intro k hk hk' S U V K L d hs hstat hp ho hv hK hKU hL hLU hd hd' hm hn
  refine h hk hk' hs ⟨0,1,by norm_num,?_⟩ hp ho hv hK hKU hL hLU hd hd' hm hn
  simpa only [one_smul,zero_add] using hstat

end RemovableSingularityLean.IntrinsicFlux
