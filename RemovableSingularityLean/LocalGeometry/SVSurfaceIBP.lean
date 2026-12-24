/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLocalize
import RemovableSingularityLean.LocalGeometry.SVContinuity
import RemovableSingularityLean.LocalGeometry.SVGlue
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.SVCof
import RemovableSingularityLean.LocalGeometry.JOTangent

/-!
# Integrating the normal variation on overlapping patches

§2. The derivative terms of a subordinate partition
cancel after summing the weighted identities. No single graph or
global continuous frame is required for the support of the test.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}
variable {x : Plane} {y : E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "a" => svShape M N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)
local notation "Q₀" => (fun y => svQuadratic F M N f (y,svJet M N u y))
local notation "V₀" => (fun y => secondVariationDensity F Y y (N y))
local notation "C₀" => svBoundary F M N f u

theorem sv_quadratic_continuous (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hreg : ∀ y ∈ M, ContDiffAt ℝ 3 (Function.uncurry F) (y,N y))
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0) :
    ContinuousOn (svQuadratic F M N f) (M ×ˢ univ) := by
  obtain ⟨hP,hq,_⟩ := sv_continuity hcov hreg hdata
  have hp : MapsTo Prod.fst (M ×ˢ (univ : Set (ℝ × E3))) M := fun _ hz => hz.1
  have hc := hP.comp continuousOn_fst hp
  have hv : ContinuousOn (fun z : E3 × (ℝ × E3) => z.2.2) (M ×ˢ univ) :=
    continuous_snd.snd.continuousOn
  have hu : ContinuousOn (fun z : E3 × (ℝ × E3) => z.2.1) (M ×ˢ univ) :=
    continuous_snd.fst.continuousOn
  exact ((hc.clm_apply hv).clm_apply hv).sub ((hq.comp continuousOn_fst hp).mul (hu.pow 2))

private theorem sv_vanish (p : SVPatch M N) (hx : x ∈ ball 0 p.r)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (p.X x,N (p.X x)))
    (hh : ∀ (z : E3) (t : ℝ), F (p.X x) (t • z) = |t| * F (p.X x) z)
    (hY : ContDiff ℝ 1 Y) (hz : ∀ᶠ z in 𝓝[M] (p.X x), Y z = 0) : V₀ (p.X x) = 0 := by
  have h := ball_subset_closedBall hx
  have hX := (p.hc x h).differentiableAt (by decide)
  have he : Y ∘ p.X =ᶠ[𝓝 x] fun _ => 0 :=
    (tendsto_nhdsWithin_iff.mpr ⟨hX.continuousAt,
      (isOpen_ball.eventually_mem hx).mono fun _ ht => (sv_patch_mem p ht).1⟩).eventually hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_const, fderiv_comp _ (hY.differentiable one_ne_zero _) hX] at hd
  obtain ⟨e, he', het⟩ := jo_patch_frame (p.hn _ h)
  have hv : ∀ v, ⟪N (p.X x),v⟫ = 0 →
      D Y (p.X x) v = (0 : ℝ) • (0 : E3 →L[ℝ] E3) v + ⟪(0 : E3),v⟫ • N (p.X x) := by
    intro v hv
    obtain ⟨t, rfl⟩ := (jo_patch_range (p.hn x h) (p.hi x h) (p.ht x h) v).mp hv
    simpa using DFunLike.congr_fun hd t
  have hy : Y (p.X x) = (0 : ℝ) • N (p.X x) := by
    rw [zero_smul]
    exact he.self_of_nhds
  simpa using sv_second_variation hg hh (p.hn _ h) he' het
    (T := 0) (by simp) (by simp) (inner_zero_right _) hy hv

theorem sv_surface_ibp
    (hM : MeasurableSet M) (hreg : ∀ y ∈ M, ContDiffAt ℝ 3 (Function.uncurry F) (y,N y))
    (hh : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y)
    (he : ∀ y ∈ M, Y y = u y • N y)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O) (hN : ContinuousOn N M) (hμ : μ M < ⊤)
    {k : Set E3} (hk : IsCompact k) (hkm : k ⊆ M)
    (hku : ∀ y ∈ M, u y ≠ 0 → y ∈ k)
    (hi : IntegrableOn V₀ M μ) :
    (∫ y in M, V₀ y ∂μ) = ∫ y in M, Q₀ y ∂μ := by
  have hz (y) (hy : y ∈ M) (h : y ∉ k) : ∀ᶠ z in 𝓝[M] y, u z = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds h)] with z hz hzk
    exact not_ne_iff.mp (mt (hku z hz) hzk)
  have hzero (y) (hy : y ∈ M) (h : y ∉ k) : Q₀ y = 0 := by
    simp [sv_jet_zero (N := N) (hz y hy h) hy, svQuadratic]
  have hc : ContinuousOn Q₀ M := (sv_quadratic_continuous hcov hreg hdata).comp
    (continuousOn_id.prodMk (sv_smooth_continuous hcov hN hu)) fun _ hy => ⟨hy,mem_univ _⟩
  have hj := sv_integrable hM hμ hc hk hkm
    (fun y hy h => Classical.byContradiction fun hn => h (hzero y hy hn))
  have hs (y) (hy : y ∈ M) (h : y ∉ k) : Q₀ y - V₀ y = 0 ∧ C₀ y = 0 := by
    have hu' := hz y hy h
    have hy' : u y = 0 := (show u =ᶠ[𝓝[M] y] fun _ => 0 from hu').self_of_nhdsWithin hy
    refine ⟨?_, by simp [svBoundary, hy']⟩
    rw [hzero y hy h, zero_sub, neg_eq_zero]
    obtain ⟨p,hp⟩ := hcov y hy
    obtain ⟨x,hx,rfl⟩ := (show y ∈ p.X '' ball 0 p.r by rw [← p.hiso]; exact ⟨hy,hp⟩)
    refine sv_vanish p hx (hreg _ hy) (hh _ hy).self_of_nhds hY ?_
    filter_upwards [self_mem_nhdsWithin, hu'] with z hz hu0
    rw [he z hz, hu0, zero_smul]
  have ⟨_,h⟩ := sv_glue («D» := fun y => Q₀ y - V₀ y) (C := C₀)
    hM hcov hk hkm hs (sv_localize hM hreg hh hdata hu hY he)
  rw [integral_sub hj hi] at h
  exact (sub_eq_zero.mp h).symm

end RemovableSingularityLean.LocalGeometry
