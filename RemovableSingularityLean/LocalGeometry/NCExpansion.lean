/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCPointwise
import RemovableSingularityLean.LocalGeometry.NCIntegral
import RemovableSingularityLean.LocalGeometry.NCFirst

/-!
# Energy increments and the cofactor Taylor remainder

§2. The deformation need not itself be a flow. Its full
displacement is an admissible test and stationarity cancels the
first differential. The area formula is applied on the original
surface with one measurable choice of the normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace

open RemovalCriteria MeasureTheory
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "P" => E3 × E3
local notation "J" => E3 × (E3 →L[ℝ] E3) × E3
local notation "μ" => surfaceMeasure E3
local notation "D" => fderiv ℝ
variable {S V W : Set E3} {G : E3 → E3 → ℝ} {ν X Y : E3 → E3}
  {δ l : ℝ} {Φ Ψ : ℝ → E3 → E3} {e : ℝ → ℝ}
local notation "K" => Set.prod (closure W) (sphere (0 : E3) 1)
local notation "M" => (S ⊓ W)

/-- For every sufficiently small time, the Taylor remainder integrates
to the energy increment divided by the square of the time. -/
theorem nc_increment
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y,z))
    (hs : embedded_surface S) (hp : proper_in S V) (hbV : B ⊆ V)
    (hstat : stationary (N := E3) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hφ : ∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t))
    (hj : ContinuousOn (fun p : ℝ × E3 => (Φ p.1 p.2,D (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ))
    (hi : ∀ t ∈ Ioo (-δ) δ, tsupport (Φ t - id) ⊆ W ∧ Function.Injective (Φ t) ∧
      (Φ t '' S) ∩ W = Φ t '' (S ∩ W))
    (he : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E3) G (Φ t '' S) W (e t)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      IntegrableOn (fun x => ncRemainder G Φ t (x,ν x)) M μ ∧
      (∫ x in M, ncRemainder G Φ t (x,ν x) ∂μ) = (e t - e 0) / t ^ 2 := by
  obtain ⟨hm,hμ⟩ := area_finite_of_euclidean_stationary hl hb hstat ho hk hw
  have hc := hj.mono (prod_mono (Subset.refl _) (subset_univ (closure W)))
  obtain ⟨r,hr,hri,hreg⟩ := exists_regular_flow_interval h₀ hδ hk hw hc
  have hK : IsCompact K := hk.prod (isCompact_sphere _ _)
  have hnK (x) (hx : x ∈ M) : (x,ν x) ∈ K :=
    ⟨subset_closure hx.2,mem_sphere_zero_iff_norm.mpr (hn x hx.1).1⟩
  have hA (t) (ht : t ∈ Icc (-r) r) :
      IntegrableOn (fun x => cofactorDensity G Φ t x (ν x)) M μ ∧
      e t = ∫ x in M, cofactorDensity G Φ t x (ν x) ∂μ := by
    have hu := hri ht
    have hΦ := hφ t hu
    obtain ⟨_,hinj,him⟩ := hi t hu
    have ha (x) (hx : x ∈ W) := hreg t ht x (subset_closure hx)
    refine ⟨?_,cofactor_energy_integral hh hm hν (fun x hx => hn x hx.1) hinj hΦ ha him
      (cofactor_area_of_embedded hs ho hν hn hΦ hinj (fun x hx => (ha x hx.2).2)) (he t hu)⟩
    refine nc_integrable hm hμ hν hnK hK
      (f := fun p => cofactorDensity G Φ t p.1 p.2) ?_
    let F := fun p : P => (Φ t p.1, D (Φ t) p.1, p.2)
    have hF : Continuous F := (hΦ.continuous.comp continuous_fst).prodMk
      (((hΦ.continuous_fderiv one_ne_zero).comp continuous_fst).prodMk continuous_snd)
    intro p hp
    obtain ⟨h₁,h₂⟩ := hreg t ht _ hp.1
    have hg' : ContDiffAt ℝ 2 (cofactorJetEnergy G) (F p) :=
      contDiffAt_cofactorJetEnergy (hg _ h₁ _ (cofactorNormal_ne_zero h₂
        (mem_sphere_zero_iff_norm.mp hp.2)))
    exact (hg'.continuousAt.comp (x := p) (f := F) hF.continuousAt).continuousWithinAt
  have h0 := hA 0 ⟨neg_nonpos.mpr hr.le,hr.le⟩
  simp only [cofactorDensity_zero h₀] at h0
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
  have hu := hri ht
  obtain ⟨ht₁,ht₂⟩ := hA t ht
  obtain ⟨hiL,hL⟩ := nc_first hh hg hs hp hbV hstat hν hn ho hk hw
    ((hφ t hu).sub contDiff_id) (hi t hu).1
  refine ⟨((ht₁.sub h0.1).sub hiL).div_const _,?_⟩
  simp only [ncRemainder]
  rw [integral_div]
  congr 1
  refine (integral_sub (ht₁.sub h0.1) hiL).trans ?_
  rw [hL,sub_zero,ht₂,h0.2]
  exact integral_sub ht₁ h0.1

end RemovableSingularityLean.LocalGeometry
