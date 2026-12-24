/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnSheet
public import RemovableSingularityLean.LocalGeometry.Frozen.GapLemma
import RemovableSingularityLean.IntrinsicFlux.FluxLogHeight
import RemovableSingularityLean.IntrinsicFlux.FluxSignedHeightGradient
import RemovableSingularityLean.IntrinsicFlux.FluxSignedHeightReverse
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.Clopen

public section

/-!
# Height and slope for the spherical turn

§7. Differentiate the absolute height using the locally
signed equation and compare the two normals in the reverse direction
using its logarithmic derivative. The zero components are included.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {N Y : E3 → E3} {x : E3} {l b : ℝ} {a : E3 → ℝ}

theorem full_turn_height (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hl : 0 < l) (hb : b ∈ Ioc (0:ℝ) (1/65536)) (hY : Continuous Y)
    (ha : FullTurnSheet S Y N l b a) (hx : x ∈ fullTurnDomain S Y N l b) :
    let U := fullTurnDomain S Y N l b
    let w := fun p => a p • N p
    let h := fun p => ‖w p‖
    ContDiffWithinAt ℝ 1 w S x ∧ ContDiffWithinAt ℝ 1 h S x ∧
      h x * (1 + gapBaseCurvature U x) + ‖gapBaseGradient U h x‖ ≤ 61*b ∧
      ‖N x - N (x + w x)‖ ≤ 4 * (h x * ‖gapLogGradient U w x‖) := by
  intro U w h
  have hu : U ⊆ S := fun _ h => h.1
  have ho : ∀ p ∈ U, U ∈ 𝓝[S] p := fun _ h => full_turn_domain_open h
  obtain ⟨_,heq,_,h₀,_,hxy,_⟩ := full_turn_domain_end hx
  obtain ⟨hq,_,ht,hN,hcos⟩ := ha x hx
  obtain ⟨⟨g,hg,he,hgraph⟩,hz⟩ := full_turn_sheet_local hs hp hc hn hl hb hY ha hx
  have hν (p) (hp : p ∈ S) :
      ContinuousWithinAt N S p ∧ ∀ᶠ q in 𝓝[S] p, euclideanUnitNormal S q (N q) :=
    ⟨hc p hp,eventually_mem_nhdsWithin.mono hn⟩
  have hh : h x = |a x| := by simp [h,w,norm_smul,(hn x hx.1).1]
  have hA : |a x| * (1 + gapBaseCurvature S x) ≤ 9*b := by
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx.1).2
    have hpos := add_pos_of_pos_of_nonneg zero_lt_one (gapBaseCurvature_nonneg S x)
    have hu := (le_div_iff₀ hpos).mp (((le_div_iff₀ hr).mp h₀).trans
      (cappedRadius_le_reciprocal hx.1 (‖x‖ / 100)))
    rw [heq] at hxy
    have hb' := hb.1
    have ht' : |a x| ≤ 9*b*(l*‖x‖) := by linarith only [ht,hxy]
    linarith only [mul_le_mul_of_nonneg_right ht' hpos.le,
      mul_le_mul_of_nonneg_left hu hb'.le]
  have hA' : |a x| * gapBaseCurvature S x ≤ 9*b := by
    linarith only [hA,abs_nonneg (a x)]
  obtain ⟨hw,hh',hgrad⟩ := flux_absolute_height hs hx.1 (hν x hx.1) hg he hz
  refine ⟨hw,hh',?_,?_⟩
  · have hG := flux_signed_height_gradient (f := g) hs hx.1 hq
      (by rw [he.self_of_nhdsWithin hx.1]) (hν x hx.1) (hν _ hq) hcos hg hgraph
    rw [he.self_of_nhdsWithin hx.1] at hG
    obtain ⟨he₁,he₂⟩ := flux_patch_norms hs hx hu ho
    rw [he₁,he₂ h,hh,show ‖gapBaseGradient S h x‖ = _ from hgrad]
    linarith only [hG,hA,hA',hN]
  by_cases hz' : a x = 0
  · simp [w,h,hz']
  have hlog := flux_log_height hs hx hu ho (hν x hx.1).2 hg he hz'
  rw [← show ‖gapBaseGradient S g x‖ = h x * ‖gapLogGradient U w x‖ from hlog]
  refine flux_signed_height_reverse (f := g) hs hx.1 hq (by rw [he.self_of_nhdsWithin hx.1])
    (hν x hx.1) (hν _ hq) hcos hg hgraph ?_
  rw [he.self_of_nhdsWithin hx.1]
  linarith only [hA',hb.2]

end RemovableSingularityLean.StableRemoval

/-!
# Logarithmic estimate on the selected spherical return graph

§7. The endpoint threshold is chosen before the graph,
the surface and the test. The two sheets are supplied by the same
stationary surface. The test here is any compactly supported Lipschitz
function on the open domain, prior to choosing the scaled cutoff.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem full_turn_components {S : Set E3} {N Y : E3 → E3} {l b : ℝ} {a : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ p ∈ S, euclideanUnitNormal S p (N p))
    (hl : 0 < l) (hb : b ∈ Ioc (0:ℝ) (1/65536)) (hY : Continuous Y)
    (ha : FullTurnSheet S Y N l b a) :
    let U := fullTurnDomain S Y N l b
    let w := fun p => a p • N p
    ∀ x : U, (∀ y ∈ connectedComponent x, ‖w y‖ = 0) ∨ ∀ y ∈ connectedComponent x, 0 < ‖w y‖ := by
  intro U w
  have hu : U ⊆ S := fun _ h => h.1
  let Z := {x : U | ‖w x‖ = 0}
  have hw : ContinuousOn w U := fun p h =>
    ((full_turn_height hs hp hc hn hl hb hY ha h).1.continuousWithinAt).mono hu
  have hz : IsClopen Z := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hw.norm)
      (continuous_const (y := (0:ℝ))),isOpen_iff_mem_nhds.mpr ?_⟩
    intro p h
    change ‖a p • N p‖ = 0 at h
    have h₀ : a p = 0 := by simpa [norm_smul,(hn p (hu p.property)).1] using h
    have ht : Tendsto (fun z : U => (z:E3)) (𝓝 p) (𝓝[S] p) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun z => hu z.property⟩
    have he := (full_turn_sheet_local hs hp hc hn hl hb hY ha p.property).2 h₀
    filter_upwards [ht.eventually he] with z hz
    change a z = 0 at hz
    show ‖a z • N z‖ = 0
    rw [hz,zero_smul,norm_zero]
  intro x
  by_cases hx : x ∈ Z
  · exact Or.inl fun _ hy => hz.connectedComponent_subset hx hy
  exact Or.inr fun y hy => lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm (show ‖w y‖ ≠ 0 from hz.compl.connectedComponent_subset hx hy))

theorem full_turn_gap {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (hL' : L ≤ 1) :
    ∃ b₀ C : ℝ, b₀ ∈ Ioc (0:ℝ) (1/65536) ∧ 0 < C ∧
    ∀ (G : E3 × E3 → ℝ) (W : Set E3),
      IsOpen W →
      (∀ y z : E3, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ W, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ W, ∀ n : E3, ‖n‖ = 1 →
        (L ≤ G (y, n) ∧ G (y, n) ≤ L⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => G (u, v)) y n L⁻¹ ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ {S Ω : Set E3} {Y N : E3 → E3} {l b : ℝ} {a : E3 → ℝ},
      stationary (fun y v => G (y,v)) S Ω →
      (∀ p ∈ S, Ω ∈ 𝓝 p) →
      (∀ p ∈ S ∩ closedBall (0:E3) (1/4), ball p (2*ρ) ⊆ W) →
      embedded_surface S → proper_in S P₀ → ContinuousOn N S →
      (∀ p ∈ S, euclideanUnitNormal S p (N p)) →
      0 < l → b ∈ Ioc (0:ℝ) b₀ → Continuous Y → FullTurnSheet S Y N l b a →
      let U := fullTurnDomain S Y N l b
      let w := fun p => a p • N p
      ∀ φ : E3 → ℝ, (∃ J, LipschitzOnWith J φ U) → HasCompactSupport (U.domRestrict φ) →
        let R := fun y => ‖gapBaseGradient U φ y‖ ^ 2 + (1 + gapBaseCurvature U y ^ 2) * φ y ^ 2
        let Z := fun y => φ y ^ 2 * ‖gapLogGradient U w y‖ ^ 2
        IntegrableOn R U (surfaceMeasure E3) ∧ IntegrableOn Z U (surfaceMeasure E3) ∧
        (∫ y in U, Z y ∂surfaceMeasure E3) ≤ C * ∫ y in U, R y ∂surfaceMeasure E3 := by
  obtain ⟨ε,C,hε,hC,hgap⟩ := gaplemma hρ hL hL'
  refine ⟨min (1/65536) (ε/61),C,⟨lt_min (by norm_num) (by linarith),min_le_left _ _⟩,hC,?_⟩
  intro G W hW hhom hreg hell S Ω Y N l b a hstat hΩ hm hs hp hc hn hl hb hY ha U w
  obtain ⟨hb',hε'⟩ := le_min_iff.mp hb.2
  have hb₁ : b ∈ Ioc (0:ℝ) (1/65536) := ⟨hb.1,hb'⟩
  have hu : U ⊆ S := fun _ h => h.1
  have hest := fun p (h : p ∈ U) => full_turn_height hs hp hc hn hl hb₁ hY ha h
  have hw : ContDiffOn ℝ 1 w U := fun p h => (hest p h).1.mono hu
  refine hgap G W hW hhom hreg hell S Ω U w hstat hu (fun _ h => hΩ _ (hu h)) ?_
    hw ?_ (full_turn_components hs hp hc hn hl hb₁ hY ha) ?_ ?_
  · intro p h
    obtain ⟨_,he,hr,_⟩ := full_turn_domain_end h
    exact hm _ ⟨hu h,mem_closedBall_zero_iff.mpr (he.symm.trans_le hr)⟩
  · intro p h
    obtain ⟨g,hg,he⟩ := flux_normal_chart hs (hu h) (hc _ (hu h)) (eventually_mem_nhdsWithin.mono hn)
    have hu' : U =ᶠ[𝓝 p] S := by
      filter_upwards [mem_nhdsWithin_iff_eventually.mp (full_turn_domain_open h)] with z hz
      exact ⟨fun h => hu h,hz⟩
    refine ⟨g,hg.congr hu'.symm,fun v hv => ?_⟩
    change ⟪a p • N p,v⟫ = 0
    rw [real_inner_smul_left,he.self_of_nhdsWithin (hu h),
      ((gap_local_normal_eventually hg).self_of_nhds.2.2.2 v).mp hv,mul_zero]
  · intro p h
    exact ⟨S,Ω,hstat,hΩ _ (ha p h).1,eventually_mem_nhdsWithin.mono fun z hz => (ha z hz).1⟩
  · intro p h
    exact (hest p h).2.2.1.trans (by linarith only [hε'])

end RemovableSingularityLean.StableRemoval
