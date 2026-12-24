/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksForm
public import RemovableSingularityLean.RemovalCriteria.PlaneFirstVariation
import Mathlib.Tactic.NormNum

/-!
# Cancellation of the first differential on displacements

§2. Use the actual flow of a displacement field as a
stationarity test. Its derivative at zero computes the first jet
differential even if the original deformation was not a flow.
The pointwise calculation adapts the affine path of SlideDisksSecond.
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

private theorem nc_linear_density {x n : E3}
    (hh : ∀ (v : E3) (t : ℝ), G x (t • v) = |t| * G x v)
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, n)) (hY : ContDiff ℝ 1 Y) :
    fderiv ℝ (cofactorJetEnergy G) (x, ContinuousLinearMap.id ℝ E3, n) (fieldJet Y x) =
      firstVariationDensity G Y x n := by
  let Ψ := fun (t : ℝ) (y : E3) => y + t • Y y
  let q := fun t => (Ψ t x, fderiv ℝ (Ψ t) x, n)
  have h₀ : Ψ 0 = id := by ext y; simp [Ψ]
  have hq : q 0 = (x, ContinuousLinearMap.id ℝ E3, n) := by
    simp only [q, h₀, id_eq, fderiv_id]
  have hd : HasDerivAt (fun t => Ψ t x) (Y x) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Y x)).const_add x)
  have hD : HasDerivAt (fun t => fderiv ℝ (Ψ t) x) (fderiv ℝ Y x) 0 := by
    have he (t : ℝ) : fderiv ℝ (Ψ t) x = ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ Y x :=
      ((hasFDerivAt_id x).add (((hY.differentiable one_ne_zero x).hasFDerivAt).const_smul t)).fderiv
    simp only [he]
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (fderiv ℝ Y x)).const_add (ContinuousLinearMap.id ℝ E3))
  have hH : ContDiffAt ℝ 2 (cofactorJetEnergy G) (q 0) := by
    rw [hq]
    exact contDiffAt_cofactorJetEnergy (by simpa only [cofactorNormal_id] using hg)
  have hdq : HasDerivAt q (fieldJet Y x) 0 :=
    hd.prodMk (hD.prodMk (hasDerivAt_const _ n))
  have h := (hH.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hdq
  rw [hq] at h
  exact h.unique (hasDerivAt_cofactorDensity hh (hg.differentiableAt (by norm_num)) h₀ hd hD)

/-- The linear Taylor term integrates to zero on any admissible C¹ displacement. -/
theorem nc_first
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y,z))
    (hs : embedded_surface S) (hp : proper_in S V) (hbV : B ⊆ V)
    (hstat : stationary (N := E3) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W) :
    let L := fun x => D (cofactorJetEnergy G) (x,ContinuousLinearMap.id ℝ E3,ν x)
      (fieldJet Y x)
    IntegrableOn L (S ∩ W) μ ∧ (∫ x in S ∩ W, L x ∂μ) = 0 := by
  intro L
  obtain ⟨δ,Φ,e,hδ,h₀,hf,he,hd⟩ :=
    hstat Y (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hk hw hsub
  have he' : ∀ᶠ t in 𝓝 0, has_energy (N := E3) G (Φ t '' S) W (e t) :=
    by filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht using he t ht
  obtain ⟨hi,hd'⟩ := (unit_chart_flow_derivative hh
    (fun y hy z hz => (hg y hy z hz).of_le (by decide)) hs hp ho hk (hw.trans hbV) hw
    hY hsub hδ h₀ hf).2 e he' ν hν hn
  have h : EqOn L (fun x => firstVariationDensity G Y x (ν x)) (S ∩ W) := by
    intro x hx
    have hu := hw (subset_closure hx.2)
    exact nc_linear_density (hh x hu)
      (hg _ hu _ (norm_ne_zero_iff.mp ((hn _ hx.1).1.trans_ne one_ne_zero))) hY
  exact ⟨hi.congr_fun h.symm ((variation_test.exists_has_energy hstat ho hk hw).choose_spec.1),
    (setIntegral_congr_fun ((variation_test.exists_has_energy hstat ho hk hw).choose_spec.1)
      h).trans (hd'.unique hd)⟩

end RemovableSingularityLean.LocalGeometry
