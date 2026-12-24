/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVSurfaceFlow
import RemovableSingularityLean.LocalGeometry.SVSurfaceExtend

/-!
# Normal flow realizing a compact speed

§2. The frame is chosen before the test. Construct the
ambient extension, obtain the flow and its measured energy from
stationarity, and identify its second derivative. The formula for
any other extension is given by `sv_surface_flow`.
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
local notation "M₀" => (S ⊓ W)
local notation "a" => svShape M₀ N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)
local notation "Q₀" => (fun y => svQuadratic F M₀ N f (y,svJet M₀ N u y))
open scoped Manifold

theorem sv_second
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) :
    ∃ e : E3 → Fin 2 → E3,
      (∀ y ∈ M₀, ‖N y‖ = 1 ∧
        (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
        Orthonormal ℝ (e y) ∧ (∀ i, ⟪N y,e y i⟫ = 0) ∧
        joCurvature F (y,N y) (e y) (fun i => a y (e y i)) = 0) ∧
      ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport ((S ∩ W).domRestrict φ) →
        ∃ (V : E3 → E3) (δ : ℝ) (Φ : ℝ → E3 → E3) (E d : ℝ → ℝ),
          ContDiff ℝ 1 V ∧ tsupport V ⊆ W ∧ (∀ y ∈ M₀, V y = φ y • N y) ∧
          0 < δ ∧ Φ 0 = id ∧
          (∀ y, IsMIntegralCurveOn (I := 𝓘(ℝ, E3)) (fun t => Φ t y) V (Ioo (-δ) δ)) ∧
          (∀ t ∈ Ioo (-δ) δ, has_energy (N := E3) F (Φ t '' S) W (E t)) ∧
          HasDerivAt E 0 0 ∧ (∀ᶠ t in 𝓝 0, HasDerivAt E (d t) t) ∧
          HasDerivAt d (∫ y in M₀, svQuadratic F M₀ N e (y,svJet M₀ N φ y) ∂μ) 0 := by
  have hcov := sv_cover hs ho hN hn
  obtain ⟨e, hdata⟩ := sv_surface_fields (M := M₀) hl hb hh hg hs hstat
    (fun _ hy => ⟨hy.1,(hw (subset_closure hy.2)).1⟩) hcov
  refine ⟨e,hdata,?_⟩
  intro φ hu hk
  obtain ⟨V,hV,hsub,he⟩ := sv_surface_extend ho inter_subset_right hcov hu hk
  obtain ⟨δ,Φ,E,hδ,h₀,hΦ,hE,hfirst⟩ :=
    hstat V (contMDiff_vectorSpace_iff_contDiff.mpr hV) W ho hkW hw hsub
  let k := Subtype.val '' tsupport ((S ∩ W).domRestrict φ)
  have hc : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hkm : k ⊆ M₀ := fun _ ⟨z,_,hz⟩ => hz ▸ z.property
  have hku (y) (hy : y ∈ M₀) (h : φ y ≠ 0) : y ∈ k :=
    ⟨⟨y,hy⟩, subset_tsupport ((S ∩ W).domRestrict φ) h, rfl⟩
  obtain ⟨d,hd,hd'⟩ := sv_surface_flow hl hb hh hg hs hstat ho hkW hw hN hn
    hdata hu hV hsub he hc hkm hku hδ h₀ hΦ hE
  exact ⟨V,δ,Φ,E,d,hV,hsub,he,hδ,h₀,hΦ,hE,hfirst,hd,hd'⟩

end RemovableSingularityLean.LocalGeometry
