/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
public import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
public import RemovableSingularityLean.IntrinsicFlux.FluxInverseDisk
public import RemovableSingularityLean.IntrinsicFlux.FluxPolarCorrection
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedIdentity
import RemovableSingularityLean.IntrinsicFlux.FluxFlowRadial
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform cancellation and the weak identity on the same polar disk

§5. Choose the fan radius before the
center, scale and surface. The actual Jacobi factor and inverse
chart give the weak identity on a disk with positive density. The
error on its minimizing part is dominated by the cost in FluxTurnSum.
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

local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
open MeasureTheory


local notation "Q" => ℝ × ℝ

theorem flux_fan_correction {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ C M : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B₀ : Data → Cov, ∃ β₀ : E3 × E3 → Cov, ∃ L : ℝ, 0 < L ∧
      ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      let B := B₀ ∘ fluxScaleFrame c τ
      let β := β₀ ∘ fluxScalePoint c τ
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ L) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) ∧
      ∀ {S W : Set E3} {A : Q → E3 × E3} {p a₀ b₀ : E3} {d δ : ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary F' S →
      ‖p‖ < 1 / 4 → 0 < δ → 0 < d → d ≤ ρ → MassFlowOn S A (Ioo (-δ) (2*d)) →
      (∀ θ, A (0,θ) = (p,rayDirection a₀ b₀ θ)) → ‖a₀‖ = 1 → ‖b₀‖ = 1 → ⟪a₀,b₀⟫ = 0 →
      ∃ j : Q → ℝ, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      (A q).1 ∈ K ∧ ∃ G : E3 → Q, ∀ g : E3 → ℝ, defines_surface_at 2 g S (A q).1 →
      let X := fluxPolarParam A q
      let N := gapLocalNormal g
      let E := fluxPolarFrame A G g
      let α := fun u => fluxOneForm B g (X u) (E 0 (X u))
      let J := fun u => j (fluxPolarShift q u)
      ∃ ε R : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < R ∧
        (∀ u ∈ ball (0 : Plane) R,
          let z := fluxPolarShift q u
          let x := X u
          let a := fun t => fluxRadialA F' S (A (t,z.2)).1 (A (t,z.2)).2
          z.1 ∈ Ioo 0 (2*d) ∧ z.1/2 ≤ J u ∧ G x = z ∧ defines_surface_at 2 g S x ∧
          D X u (b 0) = E 0 x ∧ D X u (b 1) = (ε * J u) • E 1 x ∧
          ∀ (f s : E3 → ℝ) (r₀ : ℝ), 0 < r₀ → s x = r₀ + z.1 →
            fluxError S s x = fluxPolarError A r₀ z →
            ENNReal.ofReal |f x ^ 2 * (fluxWedge B N E x +
              (deriv a z.1 - β (x,N x) (D N x (E 1 x))) / s x)| ≤
                fluxCorrectionCost S s f L M (|τ| * C) σ x ∧
            ∀ ν : E3 → E3, ν =ᶠ[𝓝[S] x] N →
              fluxSignedDensity F' S A ν B β f r₀ z = f x ^ 2 * (fluxWedge B N E x +
                (deriv a z.1 - β (x,N x) (D N x (E 1 x))) / s x)) ∧
        ∀ {r : ℝ} {ψ : Plane → ℝ}, 0 < r → r < R →
          ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball (0 : Plane) r →
          (∫ u in ball (0 : Plane) r, ψ u * (J u * fluxWedge B N E (X u))) =
            -(∫ u in ball (0 : Plane) r, D ψ u (b 0) * J u * α u (E 1 (X u)) -
              ε * D ψ u (b 1) * α u (E 0 (X u))) := by
  obtain ⟨H,hH,hK⟩ := flux_scaled_gauss hl hb hh hf hell
  obtain ⟨C,M,hC,hM,h⟩ := flux_scaled_correction hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => H * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, H * (2*d)^2 < 1 / 8 :=
    hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min (η/2) (1/8),C,M,by positivity,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  obtain ⟨hb₁,hh₁,hf₁,hell₁⟩ := flux_scale_inputs hb hh hf hell hτ
  obtain ⟨_,_,hrad⟩ := flux_flow_radial hl hb₁ hh₁ hf₁ hell₁
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S W A p a₀ b₀ d δ hs hp ho hstat hpos hδ hd hr hA h0 ha hb hab
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hr
  have hsmall' : H * (2*d)^2 < 1 / 8 :=
    hsmall (show d ∈ ball (0 : ℝ) η by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
      linarith only [hη,hd₁])
  obtain ⟨j,m,hjac,hinv⟩ := flux_regular_jacobi hs hp ho hpos hδ hd hd₂ hH hsmall'.le hA h0
    ha hb hab (hK hτ hs hstat)
  have hA' : MassFlowOn S A (Ioo 0 (2*d)) := fun t ht =>
    hA t ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  refine ⟨j,?_⟩
  intro q hq
  obtain ⟨hx,G,_,hG,hi,hback⟩ := hinv q hq
  obtain ⟨R₁,hR₁,h₁⟩ := flux_inverse_disk hA' isOpen_Ioo hq hG hi hback
  refine ⟨hx,G,?_⟩
  intro g hg X N E α J
  obtain ⟨ε,R₂,hε,hR₂,h₂,hw⟩ := flux_polar_pullback (j := j) hs hA' isOpen_Ioo hq hG hi hg hB
    (fun z hz => by
      obtain ⟨_,ha,hb,_,hc⟩ := hjac z.2 z.1 ⟨hz.1.le,hz.2⟩
      exact ⟨(half_pos hz.1).trans_le hc,ha,hb⟩)
  refine ⟨ε,min R₁ R₂,hε,lt_min hR₁ hR₂,?_,fun hr hrR => hw hr (hrR.trans_le (min_le_right _ _))⟩
  intro u hu z x a
  obtain ⟨hG',hi',hback'⟩ := h₁ u (ball_subset_ball (min_le_left _ _) hu)
  obtain ⟨hz,heq,hg',h₀',h₁'⟩ := h₂ u (ball_subset_ball (min_le_right _ _) hu)
  have hj := (hjac z.2 z.1 ⟨hz.1.le,hz.2⟩).2.2.2.2
  refine ⟨hz,hj,heq,hg',h₀',h₁',?_⟩
  intro f s r₀ hr₀ hs' hu'
  have hcorr := hest (j := fun t => j (t,z.2)) (m := fun t => m (t,z.2))
    (t := z.1) (θ := z.2) (A := A) (G := G) (g := g) hs hp ho hstat hδ hA hz
    (add_pos hr₀ hz.1) hG' heq hi' hback' (hjac z.2) hg' (hinv z hz).1
  have hev : E 1 x = fluxOrientedFrame (N x) (A z).2 1 := by
    change fluxOrientedFrame (N x) (A (G x)).2 1 = _
    rw [show G x = z from heq]
  constructor
  · rw [hev]
    exact flux_correction_domination hs' hu' hcorr
  intro ν hν
  obtain ⟨hv,hreg⟩ := hA' z.1 hz z.2
  have ht : Tendsto (fun w => (A w).1) (𝓝 z) (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hreg.fst.continuousAt.tendsto,?_⟩
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem hz)] with w hw
    exact (hA' _ hw w.2).1.1
  have hm : ∀ᶠ t in 𝓝 z.1, (A (t,z.2)).1 ∈ S :=
    (isOpen_Ioo.eventually_mem hz).mono fun t ht => (hA' t ht z.2).1.1
  have hn := (gap_local_normal_eventually hg').self_of_nhds.2.1
  have he := flux_oriented_frame hn hv.2.1 (flux_unit_normal hs hg' hv hm).1
  have hJ : ε * J u ≠ 0 := mul_ne_zero (by rcases hε with rfl|rfl <;> norm_num)
    ((half_pos hz.1).trans_le hj).ne'
  have hc' := flux_polar_shift (A := A) q u hreg.fst
  have hrad' := (hrad (θ := z.2) hs hstat hA' isOpen_Ioo hz (hinv z hz).1).2.2
  rw [hs']
  exact flux_signed_identity (ν := ν) β f r₀ hreg hG' hi' hg' hB (ht.eventually hν)
    hrad' hJ (hc'.2.1.symm.trans h₀') (hc'.2.2.symm.trans h₁')
    (by change ‖E 1 x‖ = 1; rw [hev]; exact he.1.1 1)


end RemovableSingularityLean.IntrinsicFlux
