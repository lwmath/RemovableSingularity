/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NCLimit
public import RemovableSingularityLean.LocalGeometry.NCComparison
import RemovableSingularityLean.LocalGeometry.NCCompose
import RemovableSingularityLean.LocalGeometry.NCComposeJet
import RemovableSingularityLean.LocalGeometry.NCTangent
import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy
import Mathlib.Tactic.Linarith

/-!
# Equality of the integrated cofactor Hessians

§2. Compose the flow of X on the right with the flow of
the tangential difference Y − X. This preserves the image as a set
and gives initial velocity Y. Both Taylor limits use the very same
measured energy, so their quadratic coefficients coincide.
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

/-- The measured cofactor Hessian at a stationary surface depends
only on the normal component, with no global orientation required. -/
theorem nc_hessian
    (hl : 0 < l) (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ G x n)
    (hh : ∀ y ∈ B, ∀ (v : E3) (t : ℝ), G y (t • v) = |t| * G y v)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y,z))
    (hs : embedded_surface S) (hp : proper_in S V) (hbV : B ⊆ V)
    (hstat : stationary (N := E3) G S B)
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B)
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (hx : tsupport X ⊆ W) (hy : tsupport Y ⊆ W)
    (htan : ∀ x ∈ S ∩ W, ∃ f : E3 → ℝ, defines_surface_at 2 f S x ∧
      D f x ((Y - X) x) = 0) :
    (∫ x in S ∩ W, secondVariationDensity G X x (ν x) ∂μ) =
      ∫ x in S ∩ W, secondVariationDensity G Y x (ν x) ∂μ := by
  let Z := Y - X
  have hZ : ContDiff ℝ 1 Z := hY.sub hX
  have hz : tsupport Z ⊆ W := by
    have h : Function.support Z ⊆ Function.support Y ∪ Function.support X := by
      intro x hx'
      by_cases h : Y x = 0
      · exact Or.inr fun hx => hx' (by simp [Z,h,hx])
      · exact Or.inl h
    exact (closure_mono h).trans (by rw [closure_union]; exact union_subset hy hx)
  have hkX := hk.of_isClosed_subset (isClosed_tsupport X) (hx.trans subset_closure)
  have hkZ := hk.of_isClosed_subset (isClosed_tsupport Z) (hz.trans subset_closure)
  obtain ⟨δ,Φ,e,hδ,h₀,hf,he,_⟩ :=
    hstat X (contMDiff_vectorSpace_iff_contDiff.mpr hX) W ho hk hw hx
  obtain ⟨Ψ,h₀',hΨ,_⟩ := exists_complete_compact_field_flow hZ hkZ
  have hf' (x) := (hΨ x).isMIntegralCurveOn (Ioo (-δ) δ)
  have hpres := nc_tangent_image hs
    (fun x hx => hp.2 ⟨hx.1,hbV (hw (subset_closure hx.2))⟩) ho hZ hz htan hδ h₀' hf'
  obtain ⟨hφ,hj⟩ := nc_flow_jet hX hkX hδ h₀ hf
  have h₁ := nc_energy_limit hl hb hh hg hs hp hbV hstat hν hn ho hk hw
    hX (nc_flow_secant hX hkX hδ h₀ hf) hδ h₀ hφ hj
    (nc_flow_support hX h₀ hf hx) he
  let A := fun t => Φ t ∘ Ψ t
  have ha : A 0 = id := by simp only [A,h₀,h₀',Function.id_comp]
  have hae (t) (ht : t ∈ Ioo (-δ) δ) : has_energy (N := E3) G (A t '' S) W (e t) := by
    rw [show A t = Φ t ∘ Ψ t from rfl,Set.image_comp,hpres t ht]
    exact he t ht
  obtain ⟨ha',hj'⟩ := nc_compose_jet hX hZ hkX hkZ hδ h₀ h₀' hf hf'
  have hqt := nc_compose_secant hX hZ hkX hkZ hδ h₀ h₀' hf hf'
  rw [show X + Z = Y by simp [Z]] at hqt
  have h₂ := nc_energy_limit hl hb hh hg hs hp hbV hstat hν hn ho hk hw
    hY hqt hδ ha ha' hj' (nc_compose_support hX hZ h₀ h₀' hf hf' hx hz) hae
  linarith only [tendsto_nhds_unique h₁ h₂]

end RemovableSingularityLean.LocalGeometry
