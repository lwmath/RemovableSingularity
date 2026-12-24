/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCExpansion
import RemovableSingularityLean.LocalGeometry.NCIntegral
import RemovableSingularityLean.RemovalCriteria.SlideDisksForm

/-!
# Quadratic coefficient for a C¹ displacement

§2. The energy coefficient depends on the limiting
initial velocity and spatial derivative, including for a
right-composed path. The limit is two-sided.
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

/-- A Taylor formula for measured energy, with no second time derivative
of the deformation in the hypotheses. -/
theorem nc_energy_limit
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y,z))
    (hs : embedded_surface S) (hp : proper_in S V) (hbV : B ⊆ V)
    (hstat : stationary (N := E3) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsec : ∀ x, ContinuousAt (ncSecant Φ Y) (0,x))
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hφ : ∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t))
    (hj : ContinuousOn (fun p : ℝ × E3 => (Φ p.1 p.2,D (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ))
    (hi : ∀ t ∈ Ioo (-δ) δ, tsupport (Φ t - id) ⊆ W ∧ Function.Injective (Φ t) ∧
      (Φ t '' S) ∩ W = Φ t '' (S ∩ W))
    (he : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E3) G (Φ t '' S) W (e t)) :
    Tendsto (fun t => (e t - e 0) / t ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 ((∫ x in M, secondVariationDensity G Y x (ν x) ∂μ) / 2)) := by
  obtain ⟨hm,hμ⟩ := area_finite_of_euclidean_stationary hl hb hstat ho hk hw
  have hinc := (nc_increment hl hb hh hg hs hp hbV hstat hν hn ho hk hw
    hδ h₀ hφ hj hi he).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hK : IsCompact K := hk.prod (isCompact_sphere _ _)
  have hnK (x) (hx : x ∈ M) : (x,ν x) ∈ K :=
    ⟨subset_closure hx.2,mem_sphere_zero_iff_norm.mpr (hn x hx.1).1⟩
  have hreg (p : P) (h : p ∈ K) : ContDiffAt ℝ 2 (Function.uncurry G) p :=
    hg _ (hw h.1) _ (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp h.2).trans_ne one_ne_zero))
  have hc : ContinuousOn (fun p : P => secondVariationDensity G Y p.1 p.2 / 2) K := by
    let A := fun p : P => (p.1,ContinuousLinearMap.id ℝ E3,p.2)
    have hA : Continuous A := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hV : Continuous (fun p : P => fieldJet Y p.1) :=
      (hY.continuous.comp continuous_fst).prodMk
        (((hY.continuous_fderiv one_ne_zero).comp continuous_fst).prodMk continuous_const)
    intro p h
    have hc : ContDiffAt ℝ 2 (cofactorJetEnergy G) (A p) :=
      contDiffAt_cofactorJetEnergy (by simpa only [A,cofactorNormal_id] using hreg p h)
    have hd := ((hc.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0)
      (by decide)).continuousAt.comp (x := p) (f := A) hA.continuousAt
    exact (((hd.clm_apply hV.continuousAt).clm_apply hV.continuousAt).div_const 2).continuousWithinAt
  have hc' : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiff ℝ 1 (Φ t) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht using hφ t ht
  have hlim := nc_integral_limit (R := ncRemainder G Φ) hm hμ hnK hK
    (hinc.mono fun _ h => h.1) hc (fun p h => nc_pointwise (hreg p h) (hsec _) hc')
  rw [integral_div] at hlim
  exact hlim.congr' (hinc.mono fun _ h => h.2)

end RemovableSingularityLean.LocalGeometry
