/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlProductJetLocal
public import RemovableSingularityLean.Weights.BandMomentDirection
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.Choose

/-!
# The two derivatives of the cutoff field on the annulus

§7. Apply both product rules on one countable cover. The
extended field stays tangent, and the same cutoff multiplies its
flux. The normal derivative and the coefficient derivative are
computed from one local normal on a common set of full measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open MeasureTheory Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_curl_product_jet {S W : Set E3} {F : E3 → E3 → ℝ}
    {N Y : E3 → E3} {L M : Fin 3 → E3 → E3}
    (hs : embedded_surface S) (ho : IsOpen W) (hp : proper_in S W)
    (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hh : ∀ x ∈ S, ∀ z (c : ℝ), F x (c • z) = |c| * F x z)
    (hF : ∀ x ∈ S, ContDiffAt ℝ 3 (Function.uncurry F) (x,N x))
    (ht : ∀ x ∈ S, ⟪N x,Y x⟫ = 0) :
    let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
    let approx := fun (V : E3 → E3) (D : Fin 3 → E3 → E3) =>
      ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (D i) 2 ((μ).restrict S) ∧
        Tendsto (fun n => eLpNorm (gradient (ψ n) - D i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
        (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (V y i))) ∧
        Tendsto (fun n => eLpNorm (ψ n - fun y => V y i) 2 ((μ).restrict S)) atTop (𝓝 0)
    let jet := fun x (g : E3 → ℝ) => ∀ e a b : E3, ⟪N x,e⟫ = 0 →
      (∀ i, a i = ⟪L i x,e⟫) → (∀ i, b i = ⟪M i x,e⟫) →
      let h := fderiv ℝ (gapLocalNormal g) x e
      ⟪N x,a⟫ = -⟪h,Y x⟫ ∧ b = svAreaFactor • (fluxIntrinsicTensor F S x a +
        (toDual ℝ E3).symm (fderiv ℝ (joP F) (x,N x) (e,h) (Y x)))
    approx Y L → approx Z M →
      ∀ᵐ x ∂(μ).restrict S, ∃ g : E3 → ℝ, defines_surface_at 2 g S x ∧
        N =ᶠ[𝓝[S] x] gapLocalNormal g ∧ jet x g := by
  intro Z approx jet hY hZ
  let good := fun x => ∃ g : E3 → ℝ, defines_surface_at 2 g S x ∧
    N =ᶠ[𝓝[S] x] gapLocalNormal g ∧ jet x g
  have hS := measurableSet_gap_surface hs
  have htest {O : Set E3} (hO : O ⊆ W) {V : E3 → E3} {D : Fin 3 → E3 → E3}
      (hV : approx V D) (i : Fin 3) (v : E3) (a : E3 → ℝ)
      (ha : ContDiff ℝ 1 a) (hk : HasCompactSupport a) (hsub : tsupport a ⊆ O) :
      let t := fun x => bandCurlPair (N x) v (V x i • gradient a x + a x • D i x)
      IntegrableOn t S μ ∧ (∫ x in S, t x ∂μ) = 0 := by
    obtain ⟨ψ,hψ,_,hl,hd,hpt,hv⟩ := hV i
    exact band_moment_direction hs hs' hm hc hn v ha (hp.isCompact_inter hk (hsub.trans hO))
      hψ hl hd hpt hv
  have hlocal (x) (hx : x ∈ S) :
      ∃ O ∈ 𝓝 x, ∀ᵐ y ∂(μ).restrict S, y ∈ O → good y := by
    obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx (hc x hx)
      ((eventually_mem_nhdsWithin).mono hn)
    obtain ⟨U,hu,hxu,he'⟩ := mem_nhdsWithin.mp he
    have h₀ := hF x hx
    rw [he.self_of_nhdsWithin hx] at h₀
    have hq : ContinuousAt (fun y => (y,gapLocalNormal g y)) x :=
      continuousAt_id.prodMk_nhds (gap_local_normal_eventually hg).self_of_nhds.1.continuousAt
    have hd : ∀ᶠ y in 𝓝 x, y ∈ W ∧ y ∈ U ∧ defines_surface_at 2 g S y ∧
        ContDiffAt ℝ 3 (Function.uncurry F) (y,gapLocalNormal g y) := by
      filter_upwards [ho.mem_nhds (hp.1 hx),hu.mem_nhds hxu,gap_local_normal_eventually hg,
        hq.eventually (h₀.eventually (by simp))] with y hy hy' hy'' hy₁
      exact ⟨hy,hy',hy''.2.2.1,hy₁⟩
    obtain ⟨O,hO,ho',hxo⟩ := _root_.mem_nhds_iff.mp hd
    have hN : EqOn N (gapLocalNormal g) (S ∩ O) :=
      fun _ h => he' ⟨(hO h.2).2.1,h.1⟩
    have hw : O ⊆ W := fun _ h => (hO h).1
    have hj := band_curl_product_jet_local (g := g) hs ho' (fun y hy => (hn y hy).1)
      hh (fun _ h => (hO h).2.2) hN ht (htest hw hY) (htest hw hZ)
    refine ⟨O,ho'.mem_nhds hxo,?_⟩
    rw [inter_comm,← Measure.restrict_restrict ho'.measurableSet,
      ae_restrict_iff' ho'.measurableSet] at hj
    filter_upwards [hj] with y hy
    intro hy'
    refine ⟨g,(hO hy').2.2.1,?_,hy hy'⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho'.mem_nhds hy')]
      with z hz hz' using hN ⟨hz,hz'⟩
  choose! O hO hgood using hlocal
  have hcov' (x) (hx : x ∈ S) : O x ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds (hO x hx)
  obtain ⟨T,hT,hcount,hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hcov'
  have hall : ∀ᵐ y ∂(μ).restrict S, ∀ x ∈ T, y ∈ O x → good y :=
    (ae_ball_iff hcount).mpr fun x hx => hgood x (hT hx)
  filter_upwards [ae_restrict_mem hS,hall] with x hx h
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  exact h y hy hxy

end RemovableSingularityLean.Weights
